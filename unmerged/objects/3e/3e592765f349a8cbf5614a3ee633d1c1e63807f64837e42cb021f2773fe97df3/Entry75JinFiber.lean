import Q484.JointCrystal.Entry75JinNormalize
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Geometry Q484.Readout
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [NumberField K]
  (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [IsGalois K Ω] (A : AbelianVariety K)

def jinFiberCharts : Prop :=
  ∀ (U : (Spec (.of (𝓞 K))).Opens), GoodModel A U →
    ∀ P : A.points, ∀ n : ℕ, 0 < n →
    ∀ D : IntermediateField K Ω, ∀ [NumberField D],
    D = IntermediateField.adjoin K (fiberCoordinates A.variety n (A.extend Ω P)) →
    ∀ (v : Ideal (𝓞 K)) [hv : v.IsMaximal],
      (⟨v, inferInstance⟩ : PrimeSpectrum (𝓞 K)) ∈ basePrimes U → (n : 𝓞 K) ∉ v →
      ∀ (w : Ideal (𝓞 D)) [w.IsMaximal] [w.LiesOver v],
      ∀ y : fieldRows A.variety Ω, n • y = A.extend Ω P →
        ∃ (S : Type) (_ : CommRing S) (_ : Algebra (𝓞 K) S)
          (_ : Algebra.EssFiniteType (𝓞 K) S) (_ : Algebra.FormallyUnramified (𝓞 K) S)
          (f : S →ₐ[𝓞 K] Localization.AtPrime w) (i : Localization.AtPrime w →+* D)
          (M : Submonoid S) (T : Type) (_ : CommRing T) (_ : Algebra S T) (_ : IsLocalization M T)
          (m : Spec (.of T) ⟶ A.variety.left) (φ : T →+* Ω),
            (∀ a : 𝓞 D, i (algebraMap (𝓞 D) (Localization.AtPrime w) a) = (a : D)) ∧
            (∀ s, φ (algebraMap S T s) = algebraMap D Ω (i (f s))) ∧
            Spec.map (CommRingCat.ofHom φ) ≫ m = y.toMul.left

theorem entry75JinFiberNormalize (h : jinFiberCharts Ω A) : milneNormalization Ω A := by
  apply entry75JinNormalize A
  intro U M₀ P n hn D _ hD v _ hv hnv w _ _
  rintro z ⟨y,hy,hz⟩
  obtain ⟨S,_,_,_,_,f,i,M,T,_,_,_,m,φ,hi,hs,hm⟩ :=
    h U M₀ P n hn D hD v hv hnv w y hy
  let J := IntermediateField.adjoin K (jinOpenValues D w)
  have hj (s : S) : φ (algebraMap S T s) ∈ J := by
    rw [hs]
    apply IntermediateField.subset_adjoin
    exact ⟨i,hi,f s,⟨S,inferInstance,inferInstance,inferInstance,inferInstance,f,s,rfl⟩,rfl⟩
  let r : S →+* J := (φ.comp (algebraMap S T)).codRestrict J.toSubring hj
  have hr (s : M) : IsUnit (r s) := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have hh : φ (algebraMap S T s) = 0 := congrArg (fun x : J => (x : Ω)) h0
    exact ((IsLocalization.map_units T s).map φ).ne_zero hh
  let g : T →+* J := IsLocalization.lift hr
  have eg : (algebraMap J Ω).comp g = φ := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro s
    change algebraMap J Ω (g (algebraMap S T s)) = _
    rw [show g = IsLocalization.lift hr from rfl,IsLocalization.lift_eq]
    rfl
  have hg : fieldSpecMap J Ω ≫ Spec.map (CommRingCat.ofHom g) ≫ m = y.toMul.left := by
    rw [← Category.assoc,← hm]
    unfold fieldSpecMap
    rw [← Spec.map_comp]
    exact congrArg (fun a : T →+* Ω => Spec.map (CommRingCat.ofHom a) ≫ m) eg
  have hbase : (Spec.map (CommRingCat.ofHom g) ≫ m) ≫ A.variety.hom = fieldSpecMap K J := by
    have : Epi (fieldSpecMap J Ω) := fieldSpecMap_epi _ _
    apply (cancel_epi (fieldSpecMap J Ω)).mp
    rw [← Category.assoc,hg]
    exact (Over.w y.toMul).trans (Over.w (towerArrow K J Ω)).symm
  have desc : ∃ x, towerPoints K J Ω A.variety x = y := by
    refine ⟨Additive.ofMul (Over.homMk (Spec.map (CommRingCat.ofHom g) ≫ m) hbase),?_⟩
    apply Additive.toMul.injective
    exact Over.OverMorphism.ext hg
  exact (descends_iff_coordinates J y).mp desc hz

#print axioms entry75JinFiberNormalize
end Q484.JointCrystal
