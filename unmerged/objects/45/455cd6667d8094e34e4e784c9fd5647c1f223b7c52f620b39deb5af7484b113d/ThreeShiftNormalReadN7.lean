import Q484.MixedSlots.ThreeShiftFixedNormalN7
namespace Q484.MixedSlots
open Q484.Crystal
theorem threeShiftNormalReadN7 {V I G K : Type} [Field K] {M : V → Type}
    [∀ v, NormedField (M v)] [∀ v, DecidableEq (M v)]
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
          2*y+(model v i).a₁*x+(model v i).a₃] : Fin 3 → M v) l) :
    ∀ v, v ∉ recv → ∀ g, g ∉ exc v → ∀ i,
      ‖12*(N:M v)^4*e v (z g (i,0))‖ ≤ 1 ∧
      ‖12*(N:M v)^4*e v (z g (i,1))‖ ≤ 1 := by
  intro v hv g hg i
  obtain ⟨_,hx,hy⟩ := normal v g hg i
  have ex : e v (z g (i,0)) = affineCoords (model v i) (Q v g i) false + (model v i).b₂/12 :=
    read v hv g hg i 1 (by decide)
  have ey : e v (z g (i,1)) = 2*affineCoords (model v i) (Q v g i) true +
      (model v i).a₁*affineCoords (model v i) (Q v g i) false + (model v i).a₃ :=
    read v hv g hg i 2 (by decide)
  rw [ex,ey]
  exact ⟨hx,hy⟩
#print axioms threeShiftNormalReadN7
end Q484.MixedSlots
