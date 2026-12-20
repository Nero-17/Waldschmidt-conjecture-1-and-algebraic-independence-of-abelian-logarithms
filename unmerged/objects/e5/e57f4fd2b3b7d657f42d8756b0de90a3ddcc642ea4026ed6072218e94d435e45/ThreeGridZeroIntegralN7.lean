import Q484.MixedSlots.ThreeShiftZeroNormalN7
import Q484.HeightFull.ChosenSignedPointModel
import Q484.Division.IntegralNorm
namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull Q484.Height NumberField
open scoped NumberField
set_option maxHeartbeats 2400000 in
theorem threeGridZeroIntegralN7 {V I G K k : Type} [Field K] [NumberField K] [DecidableEq K] [Field k] [DecidableEq k] {M : V → Type}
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
    (sample : Finset G) [Add G] [DecidableEq G] (c : ℕ)
    (count : ∀ v (x : G), (sample.filter fun y => x+y ∈ exc v).card ≤ c)
    (D : I → WeierstrassCurve k) (E : I → WeierstrassCurve K)
    (labels : ∀ i, killedBy N (E i).toAffine.Point ≃+ killedBy N (D i).toAffine.Point)
    (b : ∀ i, (D i).toAffine.Point → K)
    (pos : 0 < N)
    (card : ∀ i, Nat.card {P : (D i).toAffine.Point // N • P = 0} = N^2)
    (law : ∀ i, JetModelSlopeLaw (D i) (E i) (labels i) (b i))
    (integral : ∀ i, IsIntegral ℤ (E i).a₁ ∧ IsIntegral ℤ (E i).a₂ ∧
      IsIntegral ℤ (E i).a₃ ∧ IsIntegral ℤ (E i).a₄ ∧ IsIntegral ℤ (E i).a₆)
    (torsion : ∀ v, v ∉ recv → ∀ g, g ∉ exc v → ∀ i : I,
      ∃ T : (D i).toAffine.Point, N • T = 0 ∧ T ≠ 0 ∧ z g (i,2) = b i T) :
    ∀ v, v ∉ recv → ∀ x : G,
      (sample.filter fun y => x+y ∈ exc v).card ≤ c ∧
      ∀ y ∈ sample, x+y ∉ exc v → ∀ i : I, ∀ l : Fin 3,
        ‖12*(N:M v)^4*e v (z (x+y) (i,l))‖ ≤ 1 := by
  apply threeShiftZeroNormalN7 model Q N exc normal recv e z read sample c count
  intro v hv g hg i
  obtain ⟨T,ht,nt,hz⟩ := torsion v hv g hg i
  obtain ⟨h1,h2,h3,h4,h6⟩ := integral i
  have hi : IsIntegral ℤ (((12*N^4:ℕ):K) * b i T) :=
    signed_point_integral_model (D i) (E i) (labels i) pos (card i) (b i) (law i)
      h1 h2 h3 h4 h6 T ht nt 2
  refine ⟨e v (b i T),congrArg (e v) hz,?_⟩
  have hl : ‖e v (((12*N^4:ℕ):K) * b i T)‖ ≤ 1 :=
    Q484.Division.integral_norm_le_one (e v) (⟨_,hi⟩ : 𝓞 K)
  rw [map_mul,map_natCast] at hl
  push_cast at hl
  exact hl

#print axioms threeGridZeroIntegralN7
end Q484.MixedSlots
