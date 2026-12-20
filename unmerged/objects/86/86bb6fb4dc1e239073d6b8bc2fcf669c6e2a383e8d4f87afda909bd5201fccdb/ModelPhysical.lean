import Q484.CMGrid25.ModelImage
import Q484.CMGrid25.ModelPoint
import Q484.Signed.CMPhysicalBase

namespace Q484.Signed
open Q484.Crystal Q484.Height
open scoped Classical

local instance modelPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 6000000 in
theorem cm_physical_model {I : Type} [Nonempty I] {ι : I → Type} [Finite (Σ i, ι i)]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E)
    (ha : E.a₂ ∈ F) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (m : ℕ) (extra : Set F) (hextra : extra.Finite) :
    let P := fun a : Σ i, ι i => (D a.1).isog.φ
      (bernardiShortPoint (W a.1) (D a.1).hW K (m • v a.1 a.2))
    ∃ B : IntermediateField ℚ K, NumberField B ∧ (∀ z ∈ extra, (z : K) ∈ B) ∧
      ∃ (V : WeierstrassCurve.Affine B) (e : V.baseChange K = E.toAffine)
        (Q : (Σ i, ι i) → V.Point), V.IsElliptic ∧
        ∀ j, (e ▸ weierstrassBasePoint V K (Q j) : E.toAffine.Point) = P j := by
  intro P
  let i := Classical.arbitrary I
  letI := bernardi_curve_elliptic (W i) (D i).hW K
  have rat (x : ℚ) : (x : K) ∈ F := SubfieldClass.ratCast_mem F x
  obtain ⟨h4,h6⟩ := cm_isog_coeffs ((bernardiCurve (W i)).map (algebraMap ℚ K)) E F
    (D i).isog (by simp [bernardiCurve,WeierstrassCurve.map])
    (by simp [bernardiCurve,WeierstrassCurve.map]) (rat (bernardiCurve (W i)).a₂)
    (rat (bernardiCurve (W i)).a₄) (rat (bernardiCurve (W i)).a₆) h1 h3 ha
  let coord : (Σ i, ι i) × Bool → F := fun a =>
    ⟨affineCoords E.toAffine (P a.1) a.2,
     (D a.1.1).image_mem ha h1 h3 (m • v a.1.1 a.1.2) a.2⟩
  let T := ({⟨E.a₂,ha⟩,⟨E.a₄,h4⟩,⟨E.a₆,h6⟩} : Set F) ∪ Set.range coord ∪ extra
  have ht : T.Finite := by
    have h : ({⟨E.a₂,ha⟩,⟨E.a₄,h4⟩,⟨E.a₆,h6⟩} : Set F).Finite :=
      ((Set.finite_singleton _).insert _).insert _
    exact (h.union (Set.finite_range coord)).union hextra
  obtain ⟨B,hB,inc⟩ := cm_finite_number_base F T ht
  have b2 : E.a₂ ∈ B := inc ⟨E.a₂,ha⟩ (by simp [T])
  have b4 : E.a₄ ∈ B := inc ⟨E.a₄,h4⟩ (by simp [T])
  have b6 : E.a₆ ∈ B := inc ⟨E.a₆,h6⟩ (by simp [T])
  obtain ⟨V,e,Q,hQ⟩ := cm_model_points E.toAffine P B (h1.symm ▸ B.zero_mem) b2
    (h3.symm ▸ B.zero_mem) b4 b6
    (fun a b => inc (coord (a,b)) (Or.inl (Or.inr ⟨(a,b),rfl⟩)))
  exact ⟨B,hB,fun z hz => inc z (Or.inr hz),V,e,Q,cm_model_elliptic V E.toAffine e,hQ⟩

end Q484.Signed
