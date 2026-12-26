import Telephone.Main
/-!
Checks of the definitions on small cases. Nothing else depends on this file.
-/
namespace Telephone.Examples
open Telephone

/-- The complete graph. -/
def complete (n : Nat) : Graph n where
  adj u v := decide (u ≠ v)
  symm u v := by rw [decide_eq_decide]; exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
  loopless v := by simp

/-- The path 0 - 1 - 2 - … -/
def path (n : Nat) : Graph n where
  adj u v := decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm u v := by rw [decide_eq_decide]; exact ⟨Or.symm, Or.symm⟩
  loopless v := by simp

theorem complete_connected (n : Nat) : Connected (complete n) := fun u v => by
  by_cases h : u = v
  · exact h ▸ ⟨0, .nil⟩
  · exact ⟨1, Walk.nil.step (by simp [complete, h])⟩

/-- The hypotheses of the main theorem can be met: the complete graph on four vertices. -/
example : 2 ≤ 4 ∧ Connected (complete 4) ∧ MinDegree (complete 4) 3 :=
  ⟨by decide, complete_connected 4, by decide, 0, by decide⟩

/-- Two rounds inform four mutually adjacent vertices. -/
example : Broadcast (complete 4) 0 [[(0, 1)], [(0, 2), (1, 3)]] := by
  unfold Broadcast Run Run Run Legal; decide

/-- One round does not. -/
example : ¬ Broadcast (complete 4) 0 [[(0, 1)]] := by
  unfold Broadcast Run Run Legal; decide

/-- A caller cannot make two calls in one round. -/
example : ¬ Legal (complete 4) [0] [(0, 1), (0, 2)] := by unfold Legal; decide
/-- A vertex cannot pass the message on in the round in which it receives it. -/
example : ¬ Legal (path 3) [0] [(0, 1), (1, 2)] := by unfold Legal; decide
/-- No call without an edge. -/
example : ¬ Legal (path 3) [0] [(0, 2)] := by unfold Legal; decide
/-- No call to an informed vertex, and no empty round. -/
example : ¬ Legal (path 3) [0, 1] [(0, 1)] := by unfold Legal; decide
example : ¬ Legal (path 3) [0] [] := by unfold Legal; decide

/-- On the path with three vertices, from one end, two rounds are needed. -/
example : MinDegree (path 3) 1 := ⟨by decide, 0, by decide⟩
example : Broadcast (path 3) 0 [[(0, 1)], [(1, 2)]] := by
  unfold Broadcast Run Run Run Legal; decide

example : (List.range 10).map ceilLog2 = [0, 0, 1, 2, 2, 3, 3, 3, 3, 4] := by
  simp [List.range, List.range.loop, ceilLog2, Nat.log2]

/-- With coefficient 2 in place of 3 the bound is false, whatever constant is added. -/
example (C : Nat) : ∃ (n : Nat) (g : Graph n) (s : Fin n), 2 ≤ n ∧ Connected g ∧ MinDegree g 8 ∧
    ∀ rs, Broadcast g s rs → 2 * n / (1 * 9) + ceilLog2 8 + C < rs.length :=
  coefficient_three_needed 2 1 C (by decide) 3 (by decide)

end Telephone.Examples
