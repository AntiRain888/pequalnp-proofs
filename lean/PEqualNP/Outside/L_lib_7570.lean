import PEqualNP.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PEqualNP.Outside.L_lib_7570_aux

def reach {n : ℕ} (N : Fin n → Finset (Fin n)) (r s : Fin n) :=
  ((N r).erase s).biUnion fun u => insert u ((N u).erase r)

theorem reach_bound {n Δ : ℕ} (N : Fin n → Finset (Fin n))
    (symm : ∀ r u, u ∈ N r → r ∈ N u) (deg : ∀ u, (N u).card ≤ Δ)
    (r s : Fin n) (hrs : s ∈ N r) : (reach N r s).card ≤ (Δ-1)*Δ := by
  classical
  calc
    (reach N r s).card ≤ ∑ u ∈ (N r).erase s, (insert u ((N u).erase r)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ (N r).erase s, Δ := by
      apply Finset.sum_le_sum
      intro u hu
      have hru := symm r u (Finset.mem_erase.mp hu).2
      have hc := Finset.card_insert_le u ((N u).erase r)
      rw [Finset.card_erase_of_mem hru] at hc
      have hp := Finset.card_pos.mpr ⟨r,hru⟩
      have hd := deg u
      omega
    _ = ((N r).erase s).card * Δ := by simp
    _ ≤ (Δ-1)*Δ := by
      rw [Finset.card_erase_of_mem hrs]
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (deg r) 1)

theorem reach_first {n : ℕ} (N : Fin n → Finset (Fin n)) (r s v : Fin n)
    (hv : v ∈ N r) (hvs : v ≠ s) : v ∈ reach N r s :=
  Finset.mem_biUnion.mpr ⟨v,Finset.mem_erase.mpr ⟨hvs,hv⟩,Finset.mem_insert_self _ _⟩

theorem reach_second {n : ℕ} (N : Fin n → Finset (Fin n)) (r s u v : Fin n)
    (hu : u ∈ N r) (hus : u ≠ s) (hv : v ∈ N u) (hvr : v ≠ r) : v ∈ reach N r s :=
  Finset.mem_biUnion.mpr ⟨u,Finset.mem_erase.mpr ⟨hus,hu⟩,
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvr,hv⟩)⟩

end PEqualNP.Outside.L_lib_7570_aux

open PEqualNP.Outside.L_lib_7570_aux in
theorem PEqualNP.Outside.L_lib_7570 : ∀ (n Δ : ℕ) (adj : Fin n → Fin n → Bool) (r1 r2 : Fin n),
  (∀ u v : Fin n, adj u v = adj v u) →
  (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card ≤ Δ) →
  adj r1 r2 = true →
  (∀ v : Fin n, v = r1 ∨ v = r2 ∨ adj r1 v = true ∨ adj r2 v = true ∨
    ∃ u : Fin n, (adj r1 u = true ∨ adj r2 u = true) ∧ adj u v = true) →
  n + 2 * Δ ≤ 2 * Δ ^ 2 + 2 := by
  intro n Δ adj r s hs hd he hv
  classical
  let N := fun u => Finset.univ.filter (fun v : Fin n => adj u v = true)
  have mem (u v : Fin n) : v ∈ N u ↔ adj u v = true := by simp [N]
  have symm (u v : Fin n) (h : v ∈ N u) : u ∈ N v :=
    (mem v u).mpr ((hs u v).symm.trans ((mem u v).mp h))
  have hrs := (mem r s).mpr he
  let A := reach N r s
  let B := reach N s r
  have hA := reach_bound N symm hd r s hrs
  have hB := reach_bound N symm hd s r (symm r s hrs)
  have hsub : Finset.univ ⊆ insert r (insert s (A ∪ B)) := by
    intro v _
    by_cases hvr : v = r
    · simp [hvr]
    by_cases hvs : v = s
    · simp [hvs]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    rcases hv v with h|h|h|h|⟨u,hu,h⟩
    · exact (hvr h).elim
    · exact (hvs h).elim
    · exact Finset.mem_union_left _ (reach_first N r s v ((mem r v).mpr h) hvs)
    · exact Finset.mem_union_right _ (reach_first N s r v ((mem s v).mpr h) hvr)
    · rcases hu with hru|hsu
      · by_cases heq : u = s
        · subst u
          exact Finset.mem_union_right _ (reach_first N s r v ((mem s v).mpr h) hvr)
        · exact Finset.mem_union_left _ (reach_second N r s u v ((mem r u).mpr hru) heq ((mem u v).mpr h) hvr)
      · by_cases heq : u = r
        · subst u
          exact Finset.mem_union_left _ (reach_first N r s v ((mem r v).mpr h) hvs)
        · exact Finset.mem_union_right _ (reach_second N s r u v ((mem s u).mpr hsu) heq ((mem u v).mpr h) hvs)
  have hn := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hn
  have h1 := Finset.card_insert_le r (insert s (A ∪ B))
  have h2 := Finset.card_insert_le s (A ∪ B)
  have h3 := Finset.card_union_le A B
  change A.card ≤ (Δ-1)*Δ at hA
  change B.card ≤ (Δ-1)*Δ at hB
  have hp := Finset.card_pos.mpr ⟨s,hrs⟩
  have dh := hd r
  change (N r).card ≤ Δ at dh
  cases Δ with
  | zero => omega
  | succ d =>
    simp only [Nat.succ_sub_one] at hA hB
    nlinarith
