import Q484.CrystalFull.TransportIntegralReductionCommon
import Q484.CrystalFull.TransportOpenFiniteArm
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2600000
theorem transport_preimage_tower {O F G : Type u} [CommRing O] [Field F] [Field G]
    (ρ : O →+* F) (j : F →+* G) (k : Subfield G)
    (i : k →+* F) (tower : i.comp (transportPreimageMap (j.comp ρ) k) =
      ρ.comp (transportPreimage (j.comp ρ) k).subtype)
    (K : Type u) [Field K] [Algebra F K] :
    let S := transportPreimage (j.comp ρ) k
    letI : Algebra S k := (transportPreimageMap (j.comp ρ) k).toAlgebra
    letI : Algebra k F := i.toAlgebra
    letI : Algebra k K := ((algebraMap F K).comp i).toAlgebra
    IsScalarTower k F K ∧
      (∀ r : S, ρ (r:O) = algebraMap k F (algebraMap S k r)) ∧
      ∀ r : S, algebraMap F K (ρ (r:O)) = algebraMap k K (algebraMap S k r) := by
  intro S
  letI : Algebra S k := (transportPreimageMap (j.comp ρ) k).toAlgebra
  letI : Algebra k F := i.toAlgebra
  letI : Algebra k K := ((algebraMap F K).comp i).toAlgebra
  exact ⟨IsScalarTower.of_algebraMap_eq (fun _ => rfl),
    fun r => (DFunLike.congr_fun tower r).symm,
    fun r => congrArg (algebraMap F K) (DFunLike.congr_fun tower r).symm⟩

theorem transport_preimage_reads {R k F K : Type u} [CommRing R] [Field k] [Field F] [Field K]
    [Algebra R k] [Algebra k K] [Algebra F K]
    (A A₂ : WeierstrassCurve.Affine R) (eq : A₂.map (algebraMap R k) = A.map (algebraMap R k))
    (s t : K)
    (B B₂ : Algebra.adjoin F ({s/t,t⁻¹} : Set K))
    (E E₂ D D₂ : Algebra.adjoin F ({s,t} : Set K))
    (hb : B = B₂) (he : E = E₂) (hd : D = D₂)
    (b : pdInfinityRing A) (e d : A.CoordinateRing)
    (b₂ : pdInfinityRing A₂) (e₂ d₂ : A₂.CoordinateRing)
    (left : transportOpenRead (A.map (algebraMap R k)) s t (B:K) (E:K) (D:K)
      ((traceCurveExtension A k).infinity b) ((traceCurveExtension A k).affine e)
      ((traceCurveExtension A k).affine d))
    (right : transportOpenRead (A₂.map (algebraMap R k)) s t (B₂:K) (E₂:K) (D₂:K)
      ((traceCurveExtension A₂ k).infinity b₂) ((traceCurveExtension A₂ k).affine e₂)
      ((traceCurveExtension A₂ k).affine d₂)) :
    ((traceCurveExtension A₂ k).infinity b₂ ≍ (traceCurveExtension A k).infinity b) ∧
    ((traceCurveExtension A₂ k).affine e₂ ≍ (traceCurveExtension A k).affine e) ∧
    ((traceCurveExtension A₂ k).affine d₂ ≍ (traceCurveExtension A k).affine d) := by
  exact transport_open_read_both eq right left (congrArg Subtype.val hb.symm)
    (congrArg Subtype.val he.symm) (congrArg Subtype.val hd.symm)
#print axioms transport_preimage_tower
#print axioms transport_preimage_reads
end Q484.Crystal
