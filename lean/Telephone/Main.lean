import Telephone.Upper
import Telephone.Lower
/-!
# The results

All definitions used in the statements are in `Defs.lean`.
-/
namespace Telephone

/-- **Main theorem.** Let `g` be a connected simple graph on `n ≥ 2` vertices with minimum degree
`d`. From every originator `s` there is a broadcast with at most `⌊3n/(d+1)⌋ + ⌈log₂ d⌉` rounds.
(`/` is division of natural numbers, that is, rounded down.) -/
theorem broadcast_bound {n : Nat} (hn : 2 ≤ n) (g : Graph n) (hc : Connected g) (d : Nat)
    (hd : MinDegree g d) (s : Fin n) :
    ∃ rs, Broadcast g s rs ∧ rs.length ≤ 3 * n / (d + 1) + ceilLog2 d := by
  have h1 := minDegree_pos hc hn hd
  by_cases h3 : 3 ≤ d
  · exact within_bound hc s hd.1 h3
  · exact bound_small hc s h1 (by omega) _

/-- Every connected graph has a broadcast time from each originator. -/
theorem exists_timeFrom {n : Nat} {g : Graph n} (hc : Connected g) (s : Fin n) :
    ∃ b, IsTimeFrom g s b := by
  obtain ⟨rs, h, _⟩ := within_one_by_one (g := g) hc n [s] (List.mem_singleton.2 rfl) (by simp)
    (by omega)
  obtain ⟨b, ⟨rs', h1, h2⟩, hmin⟩ := exists_least (p := fun k => ∃ rs, Broadcast g s rs ∧ rs.length = k)
    ⟨_, rs, h, rfl⟩
  exact ⟨b, ⟨rs', h1, h2⟩, fun rs'' h'' => hmin _ ⟨rs'', h'', rfl⟩⟩

/-- Every connected graph with at least one vertex has a broadcast time. -/
theorem exists_broadcastTime {n : Nat} (hn : 1 ≤ n) {g : Graph n} (hc : Connected g) :
    ∃ b, IsBroadcastTime g b := by
  let f : Fin n → Nat := fun s => Classical.choose (exists_timeFrom hc s)
  have hf : ∀ s, IsTimeFrom g s (f s) := fun s => Classical.choose_spec (exists_timeFrom hc s)
  obtain ⟨s, _, hs⟩ := exists_max f (List.ne_nil_of_mem (mem_vertices (⟨0, hn⟩ : Fin n)))
  refine ⟨f s, ⟨s, hf s⟩, fun s' b' h' => ?_⟩
  obtain ⟨rs, h1, h2⟩ := (hf s').1
  have := h'.2 rs h1
  have := hs s' (mem_vertices s')
  omega

/-- The main theorem in the form of the conjecture: `b(G) ≤ ⌊3n/(δ+1)⌋ + ⌈log₂ δ⌉`. -/
theorem conjecture_three {n : Nat} (hn : 2 ≤ n) (g : Graph n) (hc : Connected g) (d : Nat)
    (hd : MinDegree g d) (b : Nat) (hb : IsBroadcastTime g b) :
    b ≤ 3 * n / (d + 1) + ceilLog2 d := by
  obtain ⟨⟨s, hs⟩, _⟩ := hb
  obtain ⟨rs, h1, h2⟩ := broadcast_bound hn g hc d hd s
  exact Nat.le_trans (hs.2 rs h1) h2

theorem ceilLog2_two_pow (e : Nat) : ceilLog2 (2 ^ e) = e := by
  obtain ⟨h1, h2⟩ := ceilLog2_spec (2 ^ e)
  have h3 := h2 e (Nat.le_refl _)
  have h4 : e ≤ ceilLog2 (2 ^ e) := (Nat.pow_le_pow_iff_right (by omega)).1 h1
  omega

/-- For minimum degree `d = 2 ^ e ≥ 8` the bound is attained up to two rounds, for infinitely many
orders: for each `u ≥ 2` some connected graph on `u * (d + 1) + 2` vertices needs at least
`⌊3n/(d+1)⌋ + ⌈log₂ d⌉ - 2` rounds from some originator. -/
theorem bound_nearly_attained (e u : Nat) (he : 3 ≤ e) (hu : 2 ≤ u) :
    ∃ (g : Graph (u * (2 ^ e + 1) + 2)) (s : Fin (u * (2 ^ e + 1) + 2)),
      Connected g ∧ MinDegree g (2 ^ e) ∧ ∀ rs, Broadcast g s rs →
        3 * (u * (2 ^ e + 1) + 2) / (2 ^ e + 1) + ceilLog2 (2 ^ e) ≤ rs.length + 2 := by
  have hd : 2 ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he
  refine ⟨layered (2 ^ e) u, origin (2 ^ e) u, connected_layered (by omega) hu,
    minDegree_layered (by omega) hu, fun rs h => ?_⟩
  have h1 := layered_slow (by omega) hu (Nat.le_refl _) h
  have h2 : 3 * (u * (2 ^ e + 1) + 2) / (2 ^ e + 1) = 3 * u := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega)]
    omega
  rw [h2, ceilLog2_two_pow]
  exact h1

/-- The number of triples used below is large enough. -/
theorem arith_coefficient {p q C D : Nat} (hpq : p < 3 * q) (hD : 9 ≤ D) :
    p * ((q * (C + 4) + 2) * D + 2) / (q * D) < 3 * (q * (C + 4) + 2) - 2 - C := by
  have hq : 0 < q := by omega
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hq (by omega))]
  have hC : C + 4 ≤ q * (C + 4) + 2 := by
    have : 1 * (C + 4) ≤ q * (C + 4) := Nat.mul_le_mul_right _ hq
    omega
  have hu : (q * (C + 4) + 2) * D = C * (q * D) + 4 * (q * D) + 2 * D := by
    rw [Nat.add_mul, Nat.mul_comm q, Nat.mul_assoc, Nat.add_mul]
  generalize q * (C + 4) + 2 = u at *
  have a1 : (p + 1) * (u * D + 2) ≤ 3 * q * (u * D + 2) := Nat.mul_le_mul_right _ hpq
  have a2 : (p + 1) * (u * D + 2) = p * (u * D + 2) + (u * D + 2) := Nat.succ_mul ..
  have a3 : 3 * q * (u * D + 2) = 3 * (u * (q * D)) + 6 * q := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm q u D]; omega
  have a4 : (3 * u - 2 - C) * (q * D) + (2 + C) * (q * D) = 3 * (u * (q * D)) := by
    have x : 3 * u - 2 - C + (2 + C) = 3 * u := by omega
    rw [← Nat.add_mul, x, Nat.mul_assoc]
  have a5 : (2 + C) * (q * D) = 2 * (q * D) + C * (q * D) := Nat.add_mul ..
  have a6 : q * 9 ≤ q * D := Nat.mul_le_mul_left _ hD
  omega

/-- **The coefficient 3 cannot be lowered.** Let `p / q` be a fraction smaller than 3 and `C` a
constant. The bound `⌊(p/q) · n/(d+1)⌋ + ⌈log₂ d⌉ + C` fails: some connected graph with minimum
degree `d` needs more rounds from some originator. For every power of two `d = 2 ^ e ≥ 8` there is
such a graph. -/
theorem coefficient_three_needed (p q C : Nat) (hpq : p < 3 * q) (e : Nat) (he : 3 ≤ e) :
    ∃ (n : Nat) (g : Graph n) (s : Fin n), 2 ≤ n ∧ Connected g ∧ MinDegree g (2 ^ e) ∧
      ∀ rs, Broadcast g s rs → p * n / (q * (2 ^ e + 1)) + ceilLog2 (2 ^ e) + C < rs.length := by
  have hd : 2 ^ 3 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he
  -- a long chain of triples
  let u := q * (C + 4) + 2
  refine ⟨u * (2 ^ e + 1) + 2, layered (2 ^ e) u, origin (2 ^ e) u, by omega,
    connected_layered (by omega) (by omega), minDegree_layered (by omega) (by omega),
    fun rs h => ?_⟩
  have h1 := layered_slow (by omega) (by omega) (Nat.le_refl _) h
  rw [ceilLog2_two_pow]
  have hq : 0 < q := by omega
  have h2 := arith_coefficient (D := 2 ^ e + 1) (C := C) hpq (by omega)
  have h3 : 0 < q * (C + 4) := Nat.mul_pos hq (by omega)
  have h4 : 1 * (C + 4) ≤ q * (C + 4) := Nat.mul_le_mul_right _ hq
  have hu : u = q * (C + 4) + 2 := rfl
  rw [← hu] at h2
  generalize p * (u * (2 ^ e + 1) + 2) / (q * (2 ^ e + 1)) = a at h2 ⊢
  omega

end Telephone
