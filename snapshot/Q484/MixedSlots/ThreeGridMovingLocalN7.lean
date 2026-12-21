import Q484.MixedSlots.ThreeGridMovingCostN7
import Q484.MixedSlots.ThreeShiftLocalDenN6
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField IsDedekindDomain Q484.MixedSlots
open scoped NumberField
set_option maxHeartbeats 2200000
theorem threeGridMovingLocalN7 {F A ι S T : Type} [Field F] [NumberField F]
    (z : A → ι × Fin 3 → F) (D : ℕ) (Q J : Ideal (𝓞 F)) (X : A → Ideal (𝓞 F))
    (hQ : Q ≠ ⊥) (hX : ∀ y, X y ≠ ⊥)
    (support : S → Finset T) (c : S → T → F) (word : S → T → List (ι × Fin 3))
    (hc : ∀ u t, t ∈ support u → IdealClears Q (c u t))
    (hl : ∀ u t, t ∈ support u → (word u t).length ≤ D)
    (recv : Set (FinitePlace F)) (exc : FinitePlace F → Finset A)
    (good : ∀ v ∉ recv, ∀ y, y ∉ exc v → ∃ a : 𝓞 F,
      v.maximalIdeal.intValuation a = 1 ∧
      ∀ i, IdealClears J (algebraMap (𝓞 F) F a * z y i)) :
    let values := fun u y => ∑ t ∈ support u, c u t * ((word u t).map (z y)).prod
    let rowDen := fun y => maximalDen (fun u => values u y)
    ∀ (r : A → InfinitePlace F → ℝ) (H : ℝ),
    (∀ u y, IdealClears (Q * X y^D) (values u y)) →
    (∀ y, normalizedLogNorm (Q * X y^D) + coefficientCost ∅ (fun _ => 0) (r y) ≤ H) →
    (∀ y, rowDen y ≠ ⊥) ∧ (∀ u y, IdealClears (rowDen y) (values u y)) ∧
    (∀ y, normalizedLogNorm (rowDen y) + coefficientCost ∅ (fun _ => 0) (r y) ≤ H) ∧
    ∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ n : ℕ,
      rowDen y ≤ v.maximalIdeal.asIdeal ^ n → Q * J^D ≤ v.maximalIdeal.asIdeal ^ n := by
  classical
  intro values rowDen r H clear cost
  have localClear (v : FinitePlace F) (hv : v ∉ recv) (y : A) (hy : y ∉ exc v) :
      ∃ a : 𝓞 F, v.maximalIdeal.intValuation a = 1 ∧
        ∀ u, IdealClears (Q * J^D) (algebraMap (𝓞 F) F a * values u y) := by
    obtain ⟨a,ha,hz⟩ := good v hv y hy
    refine ⟨a^D, by rw [map_pow,ha,one_pow], ?_⟩
    have base (l : List (ι × Fin 3)) : IdealClears (J^l.length)
        (algebraMap (𝓞 F) F (a^l.length) * (l.map (z y)).prod) := by
      induction l with
      | nil => intro b _; exact ⟨b,by simp⟩
      | cons i l ih =>
        rw [List.length_cons,List.map_cons,List.prod_cons,pow_succ',pow_succ',map_mul]
        convert (hz i).mul ih using 1
        ring
    intro u
    unfold values
    rw [Finset.mul_sum]
    refine IdealClears.sum fun t ht => ?_
    let l := word u t
    have pad : IdealClears (1 : Ideal (𝓞 F)) (algebraMap (𝓞 F) F (a^(D-l.length))) :=
      fun b _ => ⟨b * a^(D-l.length), by rw [map_mul]⟩
    have h := pad.mul (base l)
    rw [one_mul,← mul_assoc,← map_mul,← pow_add,Nat.sub_add_cancel (hl u t ht)] at h
    rw [mul_left_comm]
    exact (hc u t ht).mul (h.restrict (Ideal.pow_le_pow_right (hl u t ht)))
  obtain ⟨hne,hc',hnorm,hord⟩ := threeShiftLocalDenN6 (fun y u => values u y)
    (fun y => Q * X y^D) (Q * J^D) (fun y => mul_ne_zero hQ (pow_ne_zero D (hX y)))
    (fun y u => clear u y) recv exc localClear
  exact ⟨hne,fun u y => hc' y u,fun y => (add_le_add_left (hnorm y) _).trans (cost y),hord⟩
#print axioms threeGridMovingLocalN7
end Q484.ChartPhysical
