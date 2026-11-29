import OMAStatements.S_oeis_a002062
import Mathlib

/-
A002062: Fib(n+2) + (n+2) = A006355(n+4) - A066982(n+1).

`luc` is the classical identity Lucas(m+1) = Fib(m+2) + Fib(m), by two-step induction.
After unfolding the three sequences and rewriting with it, the claim is a linear identity
between Fibonacci numbers that `Nat.fib_add_two` and `ring` close.
-/

open OMA.S_oeis_a002062

theorem OMA.luc : ∀ m, lucas (m + 1) = Nat.fib (m + 2) + Nat.fib m
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    rw [lucas, OMA.luc (m + 1), OMA.luc m]
    simp only [Nat.fib_add_two]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a002062.main := fun n => by
  simp only [A002062, A006355, A066982, OMA.luc, Nat.fib_add_two]
  push_cast
  ring
