#lang forge
/*
  A Computer model with clear instruction semantics:
  Every "step" is a complete instruction (not micro-operation).
  Instructions can be: LOAD, STORE, ADD, MOV, NOP, IMMEDIATE, SUB, MUL, etc.
  The model simulates programs with instructions on registers/memory
*/

-- Register identifiers 
abstract sig RegId {}
one sig R0, R1, R2, R3, R4, R5, R6, R7 extends RegId {}

-- Memory addresses 
abstract sig Addr {}
one sig M0, M1, M2, M3, M4, M5, M6, M7 extends Addr {}

-- Instruction types
abstract sig InstrType {}
one sig LOAD, STORE, MOV, NOP, IMM, ADD, SUB, MUL extends InstrType {}

-- Computer state
sig ComputerState {
    -- Persistent state
    regs: func RegId -> Int,
    mem: func Addr -> Int,
    pc: one Int
}

-- WELLFORMED: Catches impossible states
pred wellformed[s: ComputerState] {
    s.pc >= 0
}

-- Initial state - only PC and registers are fixed, memory can be anything
pred init[s: ComputerState] {
    all r: RegId | s.regs[r] = 0
    s.pc = 0
    wellformed[s]
}

-- LOAD instruction: mem[addr] -> reg 
pred load[pre: ComputerState, reg: RegId, addr: Addr, post: ComputerState] {
    -- Action: copy from memory to register
    post.regs[reg] = pre.mem[addr]
    
    -- Frame: everything else unchanged
    all r2: RegId - reg | post.regs[r2] = pre.regs[r2]
    post.mem = pre.mem
    post.pc = add[pre.pc, 1]
    
    wellformed[post]
}

-- STORE instruction: reg -> mem[addr] 
pred store[pre: ComputerState, reg: RegId, addr: Addr, post: ComputerState] {
    -- Action: copy from register to memory
    post.mem[addr] = pre.regs[reg]
    
    -- Frame
    post.regs = pre.regs
    all a2: Addr - addr | post.mem[a2] = pre.mem[a2]
    post.pc = add[pre.pc, 1]
    
    wellformed[post]
}

-- IMMEDIATE instruction: put a value (0-127) into R0 only
pred imm[pre: ComputerState, val: Int, post: ComputerState] {
    -- Guard: val must be between 0 and 127
    val >= 0
    val <= 127
    
    -- Action: set R0 to val
    post.regs[R0] = val
    
    -- Frame: all other registers unchanged
    all r: RegId - R0 | post.regs[r] = pre.regs[r]
    post.mem = pre.mem
    post.pc = add[pre.pc, 1]
    
    wellformed[post]
}

-- ADD instruction: R1 + R2 -> R3 only
pred add_instr[pre: ComputerState, post: ComputerState] {
    -- Action: add R1 and R2, store in R3
    post.regs[R3] = add[pre.regs[R1], pre.regs[R2]]
    
    -- Frame: all other registers unchanged
    all r: RegId - R3 | post.regs[r] = pre.regs[r]
    post.mem = pre.mem
    post.pc = add[pre.pc, 1]
    
    wellformed[post]
}

-- SUB instruction: R1 - R2 -> R3 only
pred sub_instr[pre: ComputerState, post: ComputerState] {
    -- Action: subtract R2 from R1, store in R3
    post.regs[R3] = subtract[pre.regs[R1], pre.regs[R2]]
    
    -- Frame: all other registers unchanged
    all r: RegId - R3 | post.regs[r] = pre.regs[r]
    post.mem = pre.mem
    post.pc = add[pre.pc, 1]
    
    wellformed[post]
}

-- MUL instruction: R1 * R2 -> R3 only
pred mul_instr[pre: ComputerState, post: ComputerState] {
    -- Action: multiply R1 and R2, store in R3
    post.regs[R3] = multiply[pre.regs[R1], pre.regs[R2]]
    
    -- Frame: all other registers unchanged
    all r: RegId - R3 | post.regs[r] = pre.regs[r]
    post.mem = pre.mem
    post.pc = add[pre.pc, 1]
    
    wellformed[post]
}

-- MOV instruction: src -> dest 
pred mov[pre: ComputerState, src: RegId, dest: RegId, post: ComputerState] {
    -- Guard: src and dest must be different 
    src != dest
    
    -- Action: copy register value
    post.regs[dest] = pre.regs[src]
    
    -- Frame
    all r: RegId - dest | post.regs[r] = pre.regs[r]
    post.mem = pre.mem
    post.pc = add[pre.pc, 1]
    
    wellformed[post]
}

-- NOP instruction: do nothing
pred nop[pre: ComputerState, post: ComputerState] {
    post.regs = pre.regs
    post.mem = pre.mem
    post.pc = add[pre.pc, 1]
    
    wellformed[post]
}

-- Combined instruction predicate with generic quantifiers
pred instruction[pre: ComputerState, post: ComputerState] {
    -- LOAD: any register, any memory address
    (some reg: RegId, addr: Addr | load[pre, reg, addr, post]) or
    
    -- STORE: any register, any memory address
    (some reg: RegId, addr: Addr | store[pre, reg, addr, post]) or
    
    -- IMMEDIATE: only R0, values 0-127
    (some val: Int | imm[pre, val, post]) or
    
    -- ADD: R1 + R2 -> R3 only
    add_instr[pre, post] or
    
    -- SUB: R1 - R2 -> R3 only
    sub_instr[pre, post] or
    
    -- MUL: R1 * R2 -> R3 only
    mul_instr[pre, post] or
    
    -- MOV: any two registers 
        (some src, dest: RegId | mov[pre, src, dest, post]) or
    
    -- NOP
    nop[pre, post]
}

-- Trace structure
one sig Execution {
    first: one ComputerState,
    next: pfunc ComputerState -> ComputerState
}

-- Well-formed execution 
pred wellformed_execution {
    -- Optional: First state must satisfy init
    --  init[Execution.first]

    
    -- Every step follows the transition predicate
    all s1, s2: ComputerState | s2 = Execution.next[s1] implies {
        instruction[s1, s2]
    }
    
    -- All states must be wellformed
    all s: ComputerState | wellformed[s]
    
    -- No state points to itself
    no s: ComputerState | s = Execution.next[s]
    
    -- No cycles
    no s: ComputerState | s in s.^(Execution.next)
    
    -- The sequence is linear.
    all s: ComputerState | s != Execution.first implies {
        one pre: ComputerState | s = Execution.next[pre]
    }
    no pre: ComputerState | Execution.first = Execution.next[pre]
    
    -- The sequence is connected.
    all s: ComputerState | s in Execution.first.*(Execution.next)
}

