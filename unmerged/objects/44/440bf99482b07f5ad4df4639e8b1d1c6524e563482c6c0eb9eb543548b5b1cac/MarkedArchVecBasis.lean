import Q484.HeightComplex.VectorOrbitProject

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjectionData
open Q484.Height Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (deg : E.degree = 1)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ k, standardObject A e k ⟶ E.total)
    (hs : ∀ k, s k ≫ E.projection = standardMap A e k)
    (c : K) (hc : c ≠ 0) (k : Fin E.degree) (σ : F →ₐ[K] ℂ)
    {I : Type} [CharZero F] {G : Over (Spec (.of K))}
    [GrpObj G] [IsCommMonObj G]
    (f : I → (G ⟶ E.total)) [∀ i, IsMonHom (f i)]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap K F))
local notation "Tgt" => A.pointsOver F
open Q484.Crystal Q484.Mixed ComplexFactor
local notation "Idx" => I ⊕ (Bool × Fin 2)
include deg hs hc in
theorem markedArchVecBasis [LinearOrder I] {J : I → Type} (mark : ∀ i, J i → Tgt)
    (chart : ∀ x : Tgt, x ≠ 0 → x.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2)
    {N n : ℕ} [NeZero N] (q : Src) (basis : killedBy N Src ≃+ TorsionCoords I N)
    (β : killedBy N Tgt ≃+ ZMod N × ZMod N)
    (idx : Fin n ≃ Col I (PairIndex I)) (a : Src) (hq : N • q = a)
    (expV : ℂ × ℂ →+ E.ambientPoints ℂ)
    (Z T : I → ℂ) (y : Multiplicative (Fin n → ZMod N)) (i : Idx)
    (vec : ZMod N → Src → (Bool → Fin 2 → Tgt) → Idx → F) :
    let φ := restrictPoints E.total (changeArrow σ)
    let emb := restrictPoints A.variety (changeArrow σ)
    let rows := hpOrbitInput q basis β idx
    let base := fun (z : Src) j => E.project _ (mapFieldPoints (f j) z)
    let pts := combined (base (rows y).2.1) (rows y).2.2
    let inc := vectorPairMap E (algebraMap K ℂ) (fun _ => c)
    let sec := vectorLocalAtZero E e s
    (∀ j, gridVectorHom E f φ j a = expV (Z j,T j)) →
    Good pts (marks mark) →
    (∀ r z Y, Good (base z) mark → (∀ a j, Y a j ≠ 0) →
      ∀ i, let x := chartVectorLifts E f (𝟙 A.variety) e s N z Y i
      ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
        vec r z Y i = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k / algebraMap K F c) →
    ∃ r : ℕ, r ≤ N ∧ N • (sec (emb (pts i)) + inc (σ (vec (rows y).1 (rows y).2.1 (rows y).2.2 i))) =
      r • expV (Sum.elim Z (fun _ => 0) i,Sum.elim T (fun _ => 0) i) := by
  intro φ emb rows base pts inc sec expP good hv
  obtain ⟨hy,tors,ht,he⟩ := gridOrbitVector_actual E f (𝟙 A.variety) e s φ hs q basis β idx.symm a hq
  obtain ⟨hbase,hY⟩ := (combined_good _ _ _).mp good
  obtain ⟨hchart,hval⟩ := hv (rows y).1 _ _ hbase hY i
  let x := chartVectorLifts E f (𝟙 A.variety) e s N (rows y).2.1 (rows y).2.2 i
  have hx : E.project _ x = pts i := by
    unfold x
    cases i with
    | inl j => rfl
    | inr j =>
      have hpt : mapFieldPoints (𝟙 A.variety) ((rows y).2.2 j.1 j.2) = (rows y).2.2 j.1 j.2 := by
        apply Additive.toMul.injective
        exact Category.comp_id ((rows y).2.2 j.1 j.2).toMul
      change E.project _ (chartLift E e s N (mapFieldPoints (𝟙 A.variety) ((rows y).2.2 j.1 j.2))) = (rows y).2.2 j.1 j.2
      rw [hpt]
      exact chartLift_project E e s hs N _ (chart _ (hY _ _))
  have hproj : E.project _ (changePoint E σ x) = emb (pts i) := by
    rw [← hx]
    exact congrArg Additive.ofMul (Category.assoc (changeArrow σ) x.toMul E.projection)
  have hn : emb (pts i) ≠ 0 := by
    letI : Algebra F ℂ := σ.toRingHom.toAlgebra
    have : Epi (changeArrow σ).left := fieldSpecMap_epi F ℂ
    exact (map_ne_zero_iff _ (restrictPoints_injective A.variety (changeArrow σ))).mpr (good i).1
  have hc' : (fun _ : Fin E.degree => c) ≠ 0 := fun h => hc (congrFun h k)
  have h := vectorOrbitPoint E deg e s hs _ hc' k σ x _ _ hproj hn hchart hval
  have hh := h.trans (he y i)
  let r := gridPeriodCount I (columnSplit I N (y.toAdd ∘ idx.symm)).1.1.val i
  have hr : r ≤ N := by
    unfold r
    cases i with
    | inl j => exact (ZMod.val_lt _).le
    | inr j => exact Nat.zero_le _
  refine ⟨r,hr,?_⟩
  rw [hh,smul_add,ht,add_zero,smul_comm]
  unfold r
  cases i with
  | inl j => rw [hy,expP]; rfl
  | inr j => simp [gridPeriodCount]
#print axioms markedArchVecBasis
end Q484.HeightFull


