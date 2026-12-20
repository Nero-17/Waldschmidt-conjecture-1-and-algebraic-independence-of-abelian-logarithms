import Q484.CrystalFull.ResidueSemilinear
import Q484.CrystalFull.LiftDeuring

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing

variable {k L : Type*} [Field k] [Field L] [DecidableEq L] [Algebra k L]
set_option maxHeartbeats 1600000

theorem entry75DeuringFixed [IsGalois k L]
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    (Y : WeierstrassCurve L) [Y.IsElliptic] [Infinite Y.toAffine.Point]
    (β : AddMonoid.End Y.toAffine.Point) (eq : V.map (algebraMap k L) = Y)
    (graph : represents Y (MvPolynomial.map (algebraMap k L) ∘ T) β)
    (P : Y.toAffine.Point)
    (hp : ∀ j, affineCoords Y.toAffine P j ∈ Set.range (algebraMap k L)) :
    ∀ j, affineCoords Y.toAffine (β P) j ∈ Set.range (algebraMap k L) := by
  intro j
  change _ ∈ (⊥ : IntermediateField k L)
  rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField k L),
    IntermediateField.mem_fixedField_iff]
  intro σ _
  obtain ⟨e,coord,comm⟩ := residue_marked_semilinear V T (algebraMap k L) (algebraMap k L)
    σ.toRingEquiv (RingHom.ext (fun x => σ.commutes x)) Y Y eq eq β β graph graph
  have fix : e P = P := by
    by_cases h : P = 0
    · rw [h, map_zero]
    apply affineCoords_inj Y.toAffine ((map_ne_zero_iff e e.injective).mpr h) h
    rw [coord]
    funext b
    change σ (affineCoords Y.toAffine P b) = _
    obtain ⟨z,hz⟩ := hp b
    rw [← hz, σ.commutes]
  have H := congrFun (coord (β P)) j
  rw [comm,fix] at H
  exact H.symm

theorem entry75DeuringFinite {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField B) p] [Algebra (ZMod p) (ResidueField B)]
    (k : IntermediateField (ZMod p) (ResidueField B)) [Finite k]
    (V : WeierstrassCurve k) (T : Bool × Bool → MvPolynomial Bool k)
    (Y : WeierstrassCurve (ResidueField B)) [Y.IsElliptic]
    (β : AddMonoid.End Y.toAffine.Point) (eq : V.map (algebraMap k (ResidueField B)) = Y)
    (graph : represents Y (MvPolynomial.map (algebraMap k (ResidueField B)) ∘ T) β)
    (P : Y.toAffine.Point) (hp : ∀ j, affineCoords Y.toAffine P j ∈ k) :
    ∀ j, affineCoords Y.toAffine (β P) j ∈ k := by
  haveI := trace_residue_closed B
  haveI := residue_algebraic_over_field B (ZMod p)
  haveI : Algebra.IsAlgebraic k (ResidueField B) :=
    Algebra.IsAlgebraic.tower_top (ZMod p) k (ResidueField B)
  letI : IsAlgClosure k (ResidueField B) := ⟨inferInstance,inferInstance⟩
  letI : IsGalois k (ResidueField B) := by infer_instance
  letI : Infinite Y.toAffine.Point := infinite_affine_points Y.toAffine
  intro j
  obtain ⟨z,hz⟩ := entry75DeuringFixed V T Y β eq graph P (fun i => ⟨⟨_,hp i⟩,rfl⟩) j
  rw [← hz]
  exact z.property

#print axioms entry75DeuringFinite
end Q484.JointCrystal
