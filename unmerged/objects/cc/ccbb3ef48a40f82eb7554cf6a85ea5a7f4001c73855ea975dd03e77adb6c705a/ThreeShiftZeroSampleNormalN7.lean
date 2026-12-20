import Q484.MixedSlots.ThreeShiftZeroDenN7
import Q484.MixedSlots.ThreeShiftPoleNormalN7
import Q484.MixedSlots.ThreeShiftZeroNormalN7
namespace Q484.MixedSlots
open Q484.Crystal
open scoped Classical

theorem threeShiftZeroSampleNormalN7 {B V G K : Type} [Field K] [Add G] [DecidableEq G]
    {A : B ⊕ Fin 2 → Type} [∀ i, AddCommGroup (A i)]
    {M : V → Type} [∀ v, NormedField (M v)] [∀ v, IsUltrametricDist (M v)]
    [∀ v, CharZero (M v)] [∀ v, DecidableEq (M v)]
    (model : ∀ v, (B ⊕ Fin 2) → WeierstrassCurve.Affine (M v))
    (Q : ∀ v, G → ∀ i, (model v i).Point)
    (integral : ∀ v i, ‖(model v i).a₁‖ ≤ 1 ∧ ‖(model v i).a₂‖ ≤ 1 ∧
      ‖(model v i).a₃‖ ≤ 1 ∧ ‖(model v i).a₄‖ ≤ 1 ∧ ‖(model v i).a₆‖ ≤ 1)
    (N : ℕ) (exc : V → Finset G)
    (raw : ∀ v g, g ∉ exc v → ∀ l : threeShiftPoleLabelsN7
        (threeShiftFixedPolesN7 (A:=A) (fun _ => {0})),
      Q v g l.1 ≠ 0 ∧ ‖(N:M v)^2 * affineCoords (model v l.1) (Q v g l.1) false‖ ≤ 1 ∧
        ‖(N:M v)^3 * affineCoords (model v l.1) (Q v g l.1) true‖ ≤ 1)
    (recv : Finset V) (e : ∀ v, K →+* M v) (z : G → (B ⊕ Fin 2) × Fin 3 → K)
    (read : ∀ v, v ∉ recv → ∀ g, g ∉ exc v → ∀ i,
      let x := affineCoords (model v i) (Q v g i) false
      let y := affineCoords (model v i) (Q v g i) true
      ∀ l : Fin 3, l ≠ 0 →
      e v (z g (i,(![2,0,1] : Fin 3 → Fin 3) l)) =
        (![e v (z g (i,2)),x+(model v i).b₂/12,
          2*y+(model v i).a₁*x+(model v i).a₃] : Fin 3 → M v) l)
    (sample : Finset G) (c : ℕ)
    (count : ∀ v (x : G), (sample.filter fun y => x+y ∈ exc v).card ≤ c)
    (torsion : ∀ v, v ∉ recv → ∀ g, g ∉ exc v → ∀ i,
      ∃ b : M v, e v (z g (i,2)) = b ∧ ‖12*(N:M v)^4*b‖ ≤ 1) :
    ∀ v, v ∉ recv → ∀ x : G,
      (sample.filter fun y => x+y ∈ exc v).card ≤ c ∧
      ∀ y ∈ sample, x+y ∉ exc v → ∀ i, ∀ l : Fin 3,
        ‖12*(N:M v)^4*e v (z (x+y) (i,l))‖ ≤ 1 := by
  refine threeShiftZeroNormalN7 model Q N exc ?_ recv e z read sample c count torsion
  intro v g hg i
  have hz : (0 : A i) ∈ threeShiftFixedPolesN7 (A:=A) (fun _ => {0}) i := by
    cases i <;> exact Finset.mem_singleton_self _
  obtain ⟨hne,hx,hy⟩ := raw v g hg ⟨i,0,hz⟩
  exact ⟨hne,threeShiftPoleNormalAtN7 (model v i) N _ _ (integral v i).1
    (integral v i).2.1 (integral v i).2.2.1 hx hy⟩

#print axioms threeShiftZeroSampleNormalN7
end Q484.MixedSlots
