import Q484.MixedSlots.ThreeShiftNormalReadN7
namespace Q484.MixedSlots
open Q484.Crystal
theorem threeShiftNormalFixedN7 {V I G K : Type} [Field K] {M : V → Type}
    [∀ v, NormedField (M v)] [∀ v, IsUltrametricDist (M v)] [∀ v, DecidableEq (M v)]
    (model : ∀ v, I → WeierstrassCurve.Affine (M v))
    (Q : ∀ v, G → ∀ i, (model v i).Point)
    (N : ℕ) (exc : V → Finset G)
    (normal : ∀ v g, g ∉ exc v → ∀ i,
      let x := affineCoords (model v i) (Q v g i) false
      let y := affineCoords (model v i) (Q v g i) true
      Q v g i ≠ 0 ∧ ‖12*(N:M v)^4*(x+(model v i).b₂/12)‖ ≤ 1 ∧
        ‖12*(N:M v)^4*(2*y+(model v i).a₁*x+(model v i).a₃)‖ ≤ 1)
    (recv : Finset V) (e : ∀ v, K →+* M v) (z : G → I × Fin 3 → K)
    (read : ∀ v, v ∉ recv → ∀ g, g ∉ exc v → ∀ i,
      let x := affineCoords (model v i) (Q v g i) false
      let y := affineCoords (model v i) (Q v g i) true
      ∀ l : Fin 3, l ≠ 0 →
      e v (z g (i,(![2,0,1] : Fin 3 → Fin 3) l)) =
        (![e v (z g (i,2)),x+(model v i).b₂/12,
          2*y+(model v i).a₁*x+(model v i).a₃] : Fin 3 → M v) l)
    (fixed : Fin 2 → I) (sample : Finset G) [Add G] [DecidableEq G] (c : ℕ)
    (count : ∀ v (x : G), (sample.filter fun y => x+y ∈ exc v).card ≤ c)
    (torsion : ∀ v, v ∉ recv → ∀ g, g ∉ exc v → ∀ i : Fin 2,
      ∃ b : M v, e v (z g (fixed i,2)) = b ∧ ‖(N:M v)^4*b‖ ≤ 1) :
    ∀ v, v ∉ recv → ∀ x : G,
      (sample.filter fun y => x+y ∈ exc v).card ≤ c ∧
      ∀ y ∈ sample, x+y ∉ exc v → ∀ i : Fin 2, ∀ l : Fin 3,
        ‖12*(N:M v)^4*e v (z (x+y) (fixed i,l))‖ ≤ 1 := by
  have xy := threeShiftNormalReadN7 model Q N exc normal recv e z read
  intro v hv x
  refine ⟨count v x,?_⟩
  intro y _ hg i l
  fin_cases l
  · exact (xy v hv _ hg (fixed i)).1
  · exact (xy v hv _ hg (fixed i)).2
  · obtain ⟨b,he,hb⟩ := torsion v hv _ hg i
    change ‖12*(N:M v)^4*e v (z (x+y) (fixed i,2))‖ ≤ 1
    rw [he,mul_assoc,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (show ‖(12:M v)‖ ≤ 1 by simpa using IsUltrametricDist.norm_natCast_le_one (M v) 12)).trans hb
#print axioms threeShiftNormalFixedN7
end Q484.MixedSlots
