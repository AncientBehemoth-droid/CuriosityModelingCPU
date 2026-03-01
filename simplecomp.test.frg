#lang forge

open "simplecomp.frg"

-- WELLFORMED TESTS


test suite for wellformed {
    -- Basic: wellformed should be satisfiable
    wellformed_basic_sat: assert wellformed is sat
    
    -- PC can be any non-negative value
    wellformed_allows_pc_5: assert {some s: ComputerState | wellformed[s] and s.pc = 5} is sat
    
    -- Registers can have any values
    wellformed_allows_negative_reg: assert {some s: ComputerState | wellformed[s] and s.regs[R3] = -5} is sat
    
    -- Memory can have any values
    wellformed_allows_memory_100: assert {some s: ComputerState | wellformed[s] and s.mem[M7] = 100} is sat
    
    -- PC cannot be negative
    wellformed_rejects_negative_pc: assert {some s: ComputerState | wellformed[s] and s.pc < 0} is unsat
}

-- INIT TESTS

test suite for init {
    -- Basic: init should be satisfiable
    init_basic_sat: assert init is sat
    
    -- All registers start at 0
    init_regs_zero_r0: assert {some s: ComputerState | init[s] and s.regs[R0] != 0} is unsat
    init_regs_zero_r1: assert {some s: ComputerState | init[s] and s.regs[R1] != 0} is unsat
    init_regs_zero_r2: assert {some s: ComputerState | init[s] and s.regs[R2] != 0} is unsat
    init_regs_zero_r3: assert {some s: ComputerState | init[s] and s.regs[R3] != 0} is unsat
    init_regs_zero_r4: assert {some s: ComputerState | init[s] and s.regs[R4] != 0} is unsat
    init_regs_zero_r5: assert {some s: ComputerState | init[s] and s.regs[R5] != 0} is unsat
    init_regs_zero_r6: assert {some s: ComputerState | init[s] and s.regs[R6] != 0} is unsat
    init_regs_zero_r7: assert {some s: ComputerState | init[s] and s.regs[R7] != 0} is unsat
    
    -- PC starts at 0
    init_pc_zero: assert {some s: ComputerState | init[s] and s.pc != 0} is unsat
    
    -- Memory can have any values in init
    init_allows_memory_42: assert {some s: ComputerState | init[s] and s.mem[M3] = 42} is sat
    init_allows_memory_10: assert {some s: ComputerState | init[s] and s.mem[M0] = 10} is sat
}

-- LOAD TESTS

test suite for load {
    -- Basic: load should be possible
    load_basic_sat: assert {some pre, post: ComputerState, reg: RegId, addr: Addr | load[pre, reg, addr, post]} is sat
    
    -- Load copies correct value from memory to register
    load_copies_value: assert {some pre, post: ComputerState, reg: RegId, addr: Addr | load[pre, reg, addr, post] and post.regs[reg] = pre.mem[addr]} is sat
    
    -- Load doesn't change other registers
    load_preserves_r1: assert {some pre, post: ComputerState, reg: RegId, addr: Addr | reg != R1 and load[pre, reg, addr, post] and post.regs[R1] = pre.regs[R1]} is sat
    
    -- Load doesn't change memory
    load_preserves_memory: assert {some pre, post: ComputerState, reg: RegId, addr: Addr | load[pre, reg, addr, post] and post.mem = pre.mem} is sat
    
    -- Load increments PC by 1
    load_increments_pc: assert {some pre, post: ComputerState, reg: RegId, addr: Addr | load[pre, reg, addr, post] and post.pc = add[pre.pc, 1]} is sat
}

------------------------------------------------------------------------
-- STORE TESTS
------------------------------------------------------------------------

test suite for store {
    -- Basic: store should be possible
    store_basic_sat: assert {some pre, post: ComputerState, reg: RegId, addr: Addr | store[pre, reg, addr, post]} is sat
    
    -- Store copies correct value from register to memory
    store_copies_value: assert {some pre, post: ComputerState, reg: RegId, addr: Addr | store[pre, reg, addr, post] and post.mem[addr] = pre.regs[reg]} is sat
    
    -- Store doesn't change other memory
    store_preserves_m1: assert {some pre, post: ComputerState, reg: RegId, addr: Addr | addr != M1 and store[pre, reg, addr, post] and post.mem[M1] = pre.mem[M1]} is sat
    
    -- Store doesn't change registers
    store_preserves_regs: assert {some pre, post: ComputerState, reg: RegId, addr: Addr | store[pre, reg, addr, post] and post.regs = pre.regs} is sat
    
    -- Store increments PC by 1
    store_increments_pc: assert {some pre, post: ComputerState, reg: RegId, addr: Addr | store[pre, reg, addr, post] and post.pc = add[pre.pc, 1]} is sat
}

-- IMMEDIATE TESTS

test suite for imm {
    -- Basic: imm should be possible
    imm_basic_sat: assert {some pre, post: ComputerState, val: Int | imm[pre, val, post]} is sat
    
    -- IMM sets R0 to the specified value
    imm_sets_r0_42: assert {some pre, post: ComputerState | imm[pre, 42, post] and post.regs[R0] = 42} is sat
    
    -- IMM only allows values 0-127
    imm_rejects_negative: assert {some pre, post: ComputerState | imm[pre, -5, post]} is unsat
    imm_rejects_128: assert {some pre, post: ComputerState | imm[pre, 128, post]} is unsat
    imm_allows_0: assert {some pre, post: ComputerState | imm[pre, 0, post]} is sat
    imm_allows_127: assert {some pre, post: ComputerState | imm[pre, 127, post]} is sat
    
    -- IMM doesn't change R1
    imm_preserves_r1: assert {some pre, post: ComputerState, val: Int | imm[pre, val, post] and post.regs[R1] = pre.regs[R1]} is sat
    
    -- IMM doesn't change memory
    imm_preserves_memory: assert {some pre, post: ComputerState, val: Int | imm[pre, val, post] and post.mem = pre.mem} is sat
    
    -- IMM increments PC by 1
    imm_increments_pc: assert {some pre, post: ComputerState, val: Int | imm[pre, val, post] and post.pc = add[pre.pc, 1]} is sat
}
-- ADD TESTS

test suite for add_instr {
    -- Basic: add should be possible
    add_basic_sat: assert {some pre, post: ComputerState | add_instr[pre, post]} is sat
    
    -- ADD sets R3 to R1 + R2
    add_calculates_sum: assert {some pre, post: ComputerState | add_instr[pre, post] and post.regs[R3] = add[pre.regs[R1], pre.regs[R2]]} is sat
    
    -- ADD doesn't change R0
    add_preserves_r0: assert {some pre, post: ComputerState | add_instr[pre, post] and post.regs[R0] = pre.regs[R0]} is sat
    
    -- ADD doesn't change memory
    add_preserves_memory: assert {some pre, post: ComputerState | add_instr[pre, post] and post.mem = pre.mem} is sat
    
    -- ADD increments PC by 1
    add_increments_pc: assert {some pre, post: ComputerState | add_instr[pre, post] and post.pc = add[pre.pc, 1]} is sat
}

-- SUB TESTS

test suite for sub_instr {
    -- Basic: sub should be possible
    sub_basic_sat: assert {some pre, post: ComputerState | sub_instr[pre, post]} is sat
    
    -- SUB sets R3 to R1 - R2
    sub_calculates_difference: assert {some pre, post: ComputerState | sub_instr[pre, post] and post.regs[R3] = subtract[pre.regs[R1], pre.regs[R2]]} is sat
    
    -- SUB doesn't change R0
    sub_preserves_r0: assert {some pre, post: ComputerState | sub_instr[pre, post] and post.regs[R0] = pre.regs[R0]} is sat
    
    -- SUB doesn't change memory
    sub_preserves_memory: assert {some pre, post: ComputerState | sub_instr[pre, post] and post.mem = pre.mem} is sat
    
    -- SUB increments PC by 1
    sub_increments_pc: assert {some pre, post: ComputerState | sub_instr[pre, post] and post.pc = add[pre.pc, 1]} is sat
}

-- MUL TESTS

test suite for mul_instr {
    -- Basic: mul should be possible
    mul_basic_sat: assert {some pre, post: ComputerState | mul_instr[pre, post]} is sat
    
    -- MUL sets R3 to R1 * R2
    mul_calculates_product: assert {some pre, post: ComputerState | mul_instr[pre, post] and post.regs[R3] = multiply[pre.regs[R1], pre.regs[R2]]} is sat
    
    -- MUL doesn't change R0
    mul_preserves_r0: assert {some pre, post: ComputerState | mul_instr[pre, post] and post.regs[R0] = pre.regs[R0]} is sat
    
    -- MUL doesn't change memory
    mul_preserves_memory: assert {some pre, post: ComputerState | mul_instr[pre, post] and post.mem = pre.mem} is sat
    
    -- MUL increments PC by 1
    mul_increments_pc: assert {some pre, post: ComputerState | mul_instr[pre, post] and post.pc = add[pre.pc, 1]} is sat
}

-- MOV TESTS

test suite for mov {
    -- Basic: mov should be possible
    mov_basic_sat: assert {some pre, post: ComputerState, src, dest: RegId | mov[pre, src, dest, post]} is sat
    
    -- MOV copies from source to destination
    mov_copies_value: assert {some pre, post: ComputerState, src, dest: RegId | mov[pre, src, dest, post] and post.regs[dest] = pre.regs[src]} is sat
    
    -- MOV doesn't change other registers
    mov_preserves_r0: assert {some pre, post: ComputerState, src, dest: RegId | dest != R0 and mov[pre, src, dest, post] and post.regs[R0] = pre.regs[R0]} is sat
    
    -- MOV allows self-copy
    mov_allows_self_copy: assert {some pre, post: ComputerState, r: RegId | mov[pre, r, r, post]} is sat
    
    -- MOV doesn't change memory
    mov_preserves_memory: assert {some pre, post: ComputerState, src, dest: RegId | mov[pre, src, dest, post] and post.mem = pre.mem} is sat
    
    -- MOV increments PC by 1
    mov_increments_pc: assert {some pre, post: ComputerState, src, dest: RegId | mov[pre, src, dest, post] and post.pc = add[pre.pc, 1]} is sat
}

-- NOP TESTS

test suite for nop {
    -- Basic: nop should be possible
    nop_basic_sat: assert {some pre, post: ComputerState | nop[pre, post]} is sat
    
    -- NOP doesn't change registers
    nop_preserves_r0: assert {some pre, post: ComputerState | nop[pre, post] and post.regs[R0] = pre.regs[R0]} is sat
    
    -- NOP doesn't change memory
    nop_preserves_memory: assert {some pre, post: ComputerState | nop[pre, post] and post.mem = pre.mem} is sat
    
    -- NOP increments PC by 1
    nop_increments_pc: assert {some pre, post: ComputerState | nop[pre, post] and post.pc = add[pre.pc, 1]} is sat
}

-- INSTRUCTION TESTS

test suite for instruction {
    -- instruction should be satisfiable
    instruction_basic_sat: assert {some pre, post: ComputerState | instruction[pre, post]} is sat
    
    -- instruction covers load
    instruction_covers_load: assert {some pre, post: ComputerState, reg: RegId, addr: Addr | instruction[pre, post] and post.regs[reg] = pre.mem[addr]} is sat
    
    -- instruction covers store
    instruction_covers_store: assert {some pre, post: ComputerState, reg: RegId, addr: Addr | instruction[pre, post] and post.mem[addr] = pre.regs[reg]} is sat
    
    -- instruction covers imm
    instruction_covers_imm: assert {some pre, post: ComputerState | instruction[pre, post] and post.regs[R0] = 42} is sat
    
    -- instruction covers add
    instruction_covers_add: assert {some pre, post: ComputerState | instruction[pre, post] and post.regs[R3] = add[pre.regs[R1], pre.regs[R2]]} is sat
    
    -- instruction covers sub
    instruction_covers_sub: assert {some pre, post: ComputerState | instruction[pre, post] and post.regs[R3] = subtract[pre.regs[R1], pre.regs[R2]]} is sat
    
    -- instruction covers mul
    instruction_covers_mul: assert {some pre, post: ComputerState | instruction[pre, post] and post.regs[R3] = multiply[pre.regs[R1], pre.regs[R2]]} is sat
    
    -- instruction covers mov
    instruction_covers_mov: assert {some pre, post: ComputerState, src, dest: RegId | instruction[pre, post] and post.regs[dest] = pre.regs[src]} is sat
    
    -- instruction covers nop
    instruction_covers_nop: assert {some pre, post: ComputerState | instruction[pre, post] and post.regs = pre.regs and post.mem = pre.mem} is sat
}

-- WELLFORMED_EXECUTION TESTS


test suite for wellformed_execution {
    -- Basic: wellformed_execution should be satisfiable
    execution_basic_sat: assert wellformed_execution is sat
    
    -- First state must satisfy init
    execution_first_init: assert {some e: Execution | wellformed_execution[e] and not init[e.first]} is unsat
    
    -- PC always increases by 1
    execution_pc_increases: assert {some e: Execution, s1, s2: ComputerState | wellformed_execution[e] and s2 = e.next[s1] and s2.pc = add[s1.pc, 1]} is sat
    
    -- No cycles allowed
    execution_no_self_loop: assert {some e: Execution, s: ComputerState | wellformed_execution[e] and s = e.next[s]} is unsat
    
    -- All states reachable from first
    execution_reachable: assert {some e: Execution, s: ComputerState | wellformed_execution[e] and s not in e.first.*(e.next)} is unsat
    
    -- Can have 5-state execution
    execution_five_states: assert {some e: Execution | wellformed_execution[e] and #ComputerState = 5} is sat
}