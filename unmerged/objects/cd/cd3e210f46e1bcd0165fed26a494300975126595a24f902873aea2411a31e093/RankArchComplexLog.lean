import Q484.HeightComplex.RankArchComplexTower
import Q484.HeightComplex.MarkedSelfArchBase
import Q484.HeightFull.MarkedArchProjected
import Q484.HeightFull.MarkedArchUniRealize
import Q484.HeightFull.MarkedArchClassical
import Q484.HeightFull.MarkedComplexEmbed
import Q484.HeightFull.VectorCubicEquiv
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L : Type} [Field L] [Algebra L ℂ] {A : AbelianVariety L}

variable [NumberField L]
theorem rankArchComplexLog (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ g₃ : L) (data : MarkedArchClassical E e s c g₂)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (rep : ∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point) (inj : Function.Injective φ₀)
    (compat : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1])
    (log : (markedShort g₂ g₃).Point → ℂ)
    (law : ∀ a, markedTransport (markedComplexCurve (F:=L) g₂ g₃) (u (data.projC (log a))) =
      markedMapPoint (algebraMap L ℂ) g₂ g₃ a) :
    let proj := (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC)
    let move := markedTransport (markedComplexCurve (F:=ℂ) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    let φ := u.trans ((markedTransport (markedComplexCurve (F:=L) g₂ g₃)).trans
      (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).symm)
    (∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 z hy = ![x,y,1]) ∧
    ∃ (lg : ((markedShort g₂ g₃).baseChange ℂ).Point → ℂ)
      (D : SigmaExtension ((markedShort g₂ g₃).baseChange ℂ).Point ℂ),
      (∀ a, uni (lg a) = complexPointEmbedding (markedShort g₂ g₃) ℂ a) ∧
      (∀ a b d, algebraMap ℂ ℂ ((D.μ a b d).toMul : ℂ) =
        sigmaMultiply data.S (lg a) (lg b) (lg d)) ∧
      ∀ P, lg (φ (restrictPoints A.variety (fieldPointArrow L ℂ) P)) = log (φ₀ P) := by
  intro proj move uni φ
  obtain ⟨hc,l₀,D,h₀,hr⟩ := rankArchComplexTower E e s c g₂ g₃ data u rep
  let m := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
  let f := markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)
  let j := fun a => f.symm (markedMapPoint (algebraMap L ℂ) g₂ g₃ a)
  have hj : Function.Injective j := f.symm.injective.comp (markedMapPoint_injective _ _ _)
  let lg := Function.extend j log l₀
  have same (a) : lg (j a) = log a := hj.extend_apply _ _ _
  have hnew (a) : uni (lg a) = complexPointEmbedding (markedShort g₂ g₃) ℂ a := by
    by_cases ha : ∃ b, j b = a
    · obtain ⟨b,rfl⟩ := ha
      rw [same]
      apply move.symm_apply_eq.mpr
      exact (law b).trans (markedComplexEmbed (F:=ℂ) g₂ g₃ b).symm
    · unfold lg
      rw [Function.extend_apply' _ _ _ ha]
      exact h₀ a
  refine ⟨hc,lg,D,hnew,?_,?_⟩
  · have eq (a) : uni (l₀ a) = uni (lg a) := (h₀ a).trans (hnew a).symm
    have exactness (z) : uni z = 0 ↔ ∃ a, data.Λ a = z := by
      change move.symm (m (u (data.projC z))) = 0 ↔ _
      rw [map_eq_zero_iff _ move.symm.injective,map_eq_zero_iff _ m.injective,
        map_eq_zero_iff _ u.injective,data.exactness]
    intro a b d
    exact (hr a b d).trans (data.h.mult_replace uni exactness (eq a) (eq b) (eq d))
  · intro P
    obtain ⟨_,hb⟩ := Q484.HeightComplex.markedSelfArchBase e g₂ g₃ u rep φ₀ inj compat
    have hh : φ (restrictPoints A.variety (fieldPointArrow L ℂ) P) = j (φ₀ P) := by
      rw [← hb P]
      change f.symm ((u.trans m) ((u.trans m).symm _)) = _
      rw [AddEquiv.apply_symm_apply]
    rw [hh,same]

#print axioms rankArchComplexLog
end Q484.HeightFull
