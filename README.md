### Project Objective

This project models a basic computer processor with a register file, memory, and instruction set architecture (ISA). It is not yet Turing-Complete, for it doesn't model loops, but it models interactions between memory and registers. The project features 8 general-purpose registers (R0-R7),
8 memory locations (M0-M7), and a simple instruction set architecture (LOAD, STORE, MOVE, ADD/SUB etc. ) The goal of this model is to be able to model how programs are done in several steps, to check what operations on registers are allowed, and what are not. Another goal is to lay foundation for a more complex model for a final project, possibly involving synthesizing this processor with combinatorial logic.

### Model Design and Visualization

I had several design Choices
Instruction-level steps: Each transition between states represents one complete instruction, making traces easier to understand.
Generic predicates with quantifiers: we generalize the use of some predicates like MOVE instead of writing out all 64 combinations.
Specialized register roles: For being more like real computer, I added specialized register roles. MOVE, LOAD, and STORE instructions are allowed for all. R0, aside from then, supports IMMEDIATE (loading constants). And R1, R2 are source registers for arithmetic, with R3 being the result register. R4 - R7 are general-purpose.
Linear execution traces: The Execution sig with next relation is constrained to form a linear sequence with no cycles or branching. Traces are linear, which really helps to clearly see how model works.
Customization: despite adding the initial state (everything set to 0 but memory), execution doeesn't require it to be the first state! Instead, you can customize the first state, which is the best way to get good simulations.
PGAF(Purpose, Guard, Action, Frame) - for every predicate, I used specifically this structure to ensure the inductive properties.

Visualization
The model uses the default Sterling visualizer. It is nothing special, and a little underworked. But, to follow the trace, a table view works much better, since you can clearly see which states proceed which, and how registers change. You can also see it in visualiser, if you follow the "next" arrows of states.

### Signatures and Predicates

Signatures:
RegId - Abstract set of register identifiers (R0-R7)
Addr - Abstract set of memory addresses (M0-M7)
InstrType - Enumeration of instruction types (LOAD, STORE, etc.)
ComputerState - A snapshot of the computer at one point in time (registers, memory, PC)
Execution - Links states into a trace (first state and next relation)
All those sigs are needed, because first three define elements of the simulation (we want strictly a computer with 8 registers, 8 memory and fixed instructions, to be able to test consistently). The ComputerState and Execution allow us to simulate potential programs. This is a simplified model - one of the ideas for the final project is to deepen it, make it more low-level, so that instructions are coming from the stream, and we are decoding them.

Key Predicates
Predicate Purpose
wellformed[s] Ensures no impossible states (e.g., negative PC)
init[s] Defines initial state: all registers = 0, PC = 0, memory unconstrained
load[pre, reg, addr, post] LOAD instruction: memory[addr] → register[reg]
store[pre, reg, addr, post] STORE instruction: register[reg] → memory[addr]
imm[pre, val, post] IMMEDIATE instruction: set R0 = val (0-127 only)
add_instr[pre, post] ADD instruction: R1 + R2 → R3
sub_instr[pre, post] SUB instruction: R1 - R2 → R3
mul_instr[pre, post] MUL instruction: R1 \* R2 → R3
mov[pre, src, dest, post] MOV instruction: register[src] → register[dest]
nop[pre, post] NOP instruction: no changes except PC+1
instruction[pre, post] Disjunction of all possible instructions
wellformed_execution Ensures a valid trace: init + linear steps + no cycles

The predicates all have clear purpose - wellformed ensures absurd states are inaccessible, init makes a possible initial state, predicates from load to nop implement instructions. Instruction predicate shows what registers are allowed in certain instructions. Finally, welformed_execution makes sure that our trace is proper and linear, using the inductive technique. With those predicates, we can model simple programs.

### Testing

There are extensive tests in the simplecomp.test.frg file. They are well documented, and test all of the predicates as well as their combinations.

### Documentation

All code is well documented with comments. We have:
File header: General, short overview of the model
Signature comments: What each sig represents
Predicate comments: Purpose, guard, action, frame for each predicate
Test comments: What each test verifies

The model was made with clarity and simplicity to use in mind, using clear naming conventions, separate well-documented predicates for instruction and explicit frame conditions, that does not allow garbage while also not overconstraining.
