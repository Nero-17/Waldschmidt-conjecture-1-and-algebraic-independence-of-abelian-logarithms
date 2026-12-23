import JE19Fixed
import Q484.Refs25.Torsion
import Q484.Refs25.TorsionConcrete
import Q484.Refs25.TorsionComponents
import Q484.Refs25.TorsionDimension
import Q484.Local.OpenDimension
import Q484.Local.EmbeddingDimension
import Q484.Refs25.TorsionBase
import Q484.Refs25.TorsionFinite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Local

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem fwGlobalDimensionE19 {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) (s : Spec (.of L) ⟶ Spec (.of K))
    [LocallyOfFiniteType f] :
    topologicalKrullDim (pullback f s : Scheme.{0}) ≤ topologicalKrullDim X := by
  refine openEmbeddingDimension
    (Y := fun i => ↥(pullback (X.affineCover.f i) (pullback.fst f s) : Scheme.{0}))
    (fun i => (pullback.snd (X.affineCover.f i) (pullback.fst f s)).base)
    (fun i => (pullback.snd (X.affineCover.f i) (pullback.fst f s)).isOpenEmbedding) ?_ ?_
  · intro x
    have hx : (pullback.fst f s) x ∈ ⨆ i, (X.affineCover.f i).opensRange := by
      rw [X.affineCover.iSup_opensRange]
      exact Set.mem_univ _
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨y, hy⟩ := show (pullback.fst f s) x ∈ Set.range (X.affineCover.f i) from hi
    obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := X.affineCover.f i) (g := pullback.fst f s) y x hy
    exact ⟨i, z, hz⟩
  intro i
  let e := pullbackRightPullbackFstIso f s (X.affineCover.f i)
  refine (Scheme.homeoOfIso e).isInducing.topologicalKrullDim_le.trans ?_
  refine (fwAffineDimension (X.affineCover.f i ≫ f) s).trans ?_
  exact (X.affineCover.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le

end Q484.Local


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace Q484.Local

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem fw_range_snd {X Y T : Scheme.{0}} (i : Y ⟶ X) (p : T ⟶ X) :
    Set.range (pullback.snd i p) = p ⁻¹' Set.range i := by
  ext t
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨pullback.fst i p z, ?_⟩
    exact congrArg (fun h : pullback i p ⟶ X => h z) (pullback.condition (f := i) (g := p))
  · rintro ⟨y, hy⟩
    obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := p) y t hy
    exact ⟨z, hz⟩

private theorem fw_closed_dimension {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) (s : Spec (.of L) ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (Z : Set X) (hz : IsClosed Z) :
    topologicalKrullDim ((pullback.fst f s) ⁻¹' Z) ≤ topologicalKrullDim Z := by
  let I := vanishingIdeal (X := X) ⟨Z, hz⟩
  have hr : Set.range I.subschemeι = Z := I.range_subschemeι
  have hpre : Set.range (pullback.snd I.subschemeι (pullback.fst f s)) =
      (pullback.fst f s) ⁻¹' Z := by
    rw [fw_range_snd, hr]
  rw [← hpre, ← embeddingRangeDimension
    (pullback.snd I.subschemeι (pullback.fst f s)).isClosedEmbedding.toIsEmbedding]
  refine (Scheme.homeoOfIso (pullbackRightPullbackFstIso f s I.subschemeι)).isInducing.topologicalKrullDim_le.trans ?_
  refine (fwGlobalDimensionE19 (I.subschemeι ≫ f) s).trans ?_
  exact closedImmersionDimension I.subschemeι
    (congrArg (fun W : Set X => topologicalKrullDim W) hr).le

private theorem fw_baseDimE19 {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ)
    (Z : Set (incidencePower (Fin k) A.variety).left) (hz : IsClosed Z)
    (hd : topologicalKrullDim Z ≤ d) : topologicalKrullDim (fwClosed A s k Z) ≤ d := by
  letI := fwFiniteType A k
  exact (fw_closed_dimension (incidencePower (Fin k) A.variety).hom s Z hz).trans hd

end Q484.Local


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
-- Fan–Wan 2612.01654v1 p.80 before Lemma 19.2, External.md 104.
theorem actualPowerCountE19 {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (fw : ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
      (W : Set (fwBase A s k)) (a : ℕ), IsClosed W → IsIrreducible W →
      topologicalKrullDim W = a →
      ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Over.mk s ⟶ incidencePower (Fin k) A.variety,
        ∃ T : Finset (Over.mk s ⟶ incidencePower (Fin k) A.variety),
          (∀ x : Over.mk s ⟶ incidencePower (Fin k) A.variety, x ∈ T ↔
            fwProductPow A s k N x = fwProductPow A s k N b ∧
            fwEval A s k (fwProductEquiv A s k x) ∈ W) ∧
          T.card ≤ C * N ^ (2*a)) : powerTorsionSource K L := by
  apply powerTorsionSource_of_FW_cosets
  intro A s d k Z hz h hd
  by_cases hk : k = 0
  · subst k
    refine ⟨1, fun N hN b => ?_⟩
    classical
    refine ⟨({b} : Finset (Fin 0 → (Over.mk s ⟶ A.variety))).filter (fun u => (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z), ?_, ?_⟩
    · intro u
      have hu : u = b := funext fun i => Fin.elim0 i
      subst u
      rw [Finset.mem_filter]
      exact ⟨fun hm => ⟨fun _ => rfl, hm.2⟩, fun hm => ⟨Finset.mem_singleton_self _, hm.2⟩⟩
    · exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_singleton, one_mul]; exact Nat.succ_le_of_lt (pow_pos hN _))
  · exact fw_cosets_of_components fw_baseDimE19 fw_components fw A s d k Z hz h hd
end Q484.Local
open CategoryTheory AlgebraicGeometry Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Main
open Q484.Projection.ProjectiveChart Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem actualCountGapE19 {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)
    (fw : ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
      (W : Set (fwBase A s k)) (a : ℕ), IsClosed W → IsIrreducible W →
      topologicalKrullDim W = a →
      ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Over.mk s ⟶ incidencePower (Fin k) A.variety,
        ∃ T : Finset (Over.mk s ⟶ incidencePower (Fin k) A.variety),
          (∀ x : Over.mk s ⟶ incidencePower (Fin k) A.variety, x ∈ T ↔
            fwProductPow A s k N x = fwProductPow A s k N b ∧
            fwEval A s k (fwProductEquiv A s k x) ∈ W) ∧
          T.card ≤ C * N ^ (2*a))
    {I : Type} (f : A.variety.left ⟶ space I K) (i : I) (g : ℕ) (_hg : 1 ≤ g)
    (hdim : topologicalKrullDim {x : A.variety.left | f x ∉ U K i} ≤ (g - 1 : ℕ)) :
    ∃ C : ℕ, ∀ (N n : ℕ) [NeZero N] (F : Type) [Field F] [NumberField F] [Algebra K F]
      (σ : F →ₐ[K] L) (label : (Fin n → ZMod N) →+ fieldRows E.total F),
      Function.Injective label → 2*(g-1)+2 = n → 3*(n+1)*C < N^2 → 
      let bad := univ.filter fun u : Fin n → ZMod N =>
        ((projectAmbient E F (label u)).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K i
      N^n + (n+1)*bad.card*2 < 2*N^n := by
  obtain ⟨C,hC⟩ := fixedHyperplaneGapE19 E (actualPowerCountE19 fw) f i (g-1) hdim
  refine ⟨C, ?_⟩
  intro N n inst F fld nf alg σ label hi hn hsize
  exact hC N n F σ label hi hn hsize 2 (by decide)
end Q484.Main
