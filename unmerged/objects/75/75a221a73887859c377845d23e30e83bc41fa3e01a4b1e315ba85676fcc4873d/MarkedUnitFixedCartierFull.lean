import Q484.HeightFull.MarkedUnitThreeFull
import Q484.HeightFull.MarkedUnitPivotParam
import Q484.HeightFull.MarkedThreeCharts
import Q484.HeightFull.MarkedFieldCoverFull
import Q484.HeightFull.MarkedUnitFixedPair
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart
set_option maxHeartbeats 4000000
variable {K F : Type} [Field K] [Field F]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K F] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
open Q484.Height.IntegralTorus
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K F))
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K F))

open Q484.Height Q484.Height.MarkedUnit Filter Topology
theorem markedFixedCartierFull [Infinite H] {A : Type} [AddCommGroup A]
    (D : SigmaExtension A F) (q : A) (φ : H →+ A) (π : T ⟶ C.variety) [IsMonHom π]

    (p : V →+ H) (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (κ : p.ker ≃+ Additive Fˣ) (mark : H) (inj : Function.Injective φ) (hm : φ mark = q)


    {S R X Y ζ : ℂ → ℂ} (disc : Q484.HeightGrid.SlopeDisc S R X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (log : A → ℂ) (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c))
    {lattice quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S lattice quasi)
    (fund : ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + lattice a)

    (baseMap : A →+ E) (proj : ℂ →+ E) (lift : ∀ a, proj (log a) = baseMap a)
    (emb : Function.Injective baseMap)
    (hq : q ≠ 0)
    (inc : schemeTorus K Unit ⟶ T)
    (hk : ∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc)
    (pC : G →+ E) (κC : pC.ker ≃+ Additive ℂˣ)
    (hi : ∀ a, (κC.symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ inc)
    (base : ∀ a, baseMap (φ a) = restrictPoints C.variety (fieldTowerArrow K F ℂ) a)
    (per : ∀ a, proj (lattice a) = 0)
    {t₀ : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))} (sq : IsPullback inc t₀ π 1)
    (zeros : ∀ z, S z = 0 ↔ proj z = 0)
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (mem : ∀ z, S z ≠ 0 → (proj z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hz : S z ≠ 0), pivotRatios e 2 (proj z) (mem z hz) = ![X z,Y z / 2,1])
    (h₀ : (proj 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (p₀ : pivotRatios e 1 (proj 0) h₀ = ![0,1,0])
    (near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (proj t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (proj t) h = ![2 * X t / Y t,1,2 / Y t])
    (hpC : ∀ y, (pC y).toMul = y.toMul ≫ π) (surjC : Function.Surjective pC)
    (Uₐ U₀ U₁ : C.variety.left.Opens)
    (hzero : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₀)
    (hpole : (-proj (log q)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁)
    (cover : ∀ a : E, a ≠ 0 → a + proj (log q) ≠ 0 → a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ)
    (o : Over.mk (𝟙 (Spec (.of K))) ⟶ vectorOpen C U₀) (ho : o ≫ vectorOpenMap C U₀ = 1)
    (s : vectorOpen C Uₐ ⟶ T) (t : vectorOpen C U₀ ⟶ T) (w : vectorOpen C U₁ ⟶ T)
    (hs : s ≫ π = vectorOpenMap C Uₐ) (ht : t ≫ π = vectorOpenMap C U₀)
    (hw : w ≫ π = vectorOpenMap C U₁)
    (val : G → ℂ) (vinj : ∀ y z, pC y = pC z → val y = val z → y = z)
    (mul : ∀ y z, pC z = 0 → val (y + z) = val y * val z)
    (axis : ∀ l : ℂˣ, val (chartInclusion pC κC (Additive.ofMul l)) = l)
    (pos : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₀,
      markedPivotParam e a ≠ 0 ∧ val (Additive.ofMul (vectorOpenPoint C Uₐ a h ≫ s)) =
        val (Additive.ofMul (vectorOpenPoint C U₀ a k ≫ t)) * markedPivotParam e a)
    (neg : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁,
      markedPivotParam e (a+proj (log q)) ≠ 0 ∧ val (Additive.ofMul (vectorOpenPoint C Uₐ a h ≫ s)) * markedPivotParam e (a+proj (log q)) =
        val (Additive.ofMul (vectorOpenPoint C U₁ a k ≫ w))) :
    let sT := actionNormalize s (o ≫ t)
    sT ≫ π = vectorOpenMap C Uₐ ∧
    ∃ (sF : H → V) (hsF : ∀ a, p (sF a) = a)
      (hμ : ∀ a b, κ ⟨sF a + sF b - sF (a+b), by
        change p _ = 0; rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = D.μ (φ a) (φ b) q),
      ∀ b, b ≠ 0 → b ≠ -mark →
        ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C Uₐ,
          u ≫ vectorOpenMap C Uₐ = b.toMul ∧ u ≫ sT = (sF b).toMul := by
  intro s'
  haveI : IsOpenImmersion (vectorOpenMap C Uₐ).left := inferInstanceAs (IsOpenImmersion Uₐ.ι)
  obtain ⟨t',w',hs',ht',hw',sec,orig,pole,pb,pt,pw,norm,ca,cb,cc,positive,negative⟩ :=
    markedFixedPair π pC hpC surjC κC (proj (log q)) (markedPivotParam e) Uₐ U₀ U₁ cover o ho
      s t w hs ht hw val vinj mul axis pos neg
  have fieldCover := markedFieldCoverFull φ inj mark q hm baseMap emb base _ (lift q) Uₐ cover
  have cont := markedUniformContinuous e he proj disc simple zeros mem coords h₀ p₀ near
  obtain ⟨O,hO,a,ha,charts⟩ := markedThreeCharts e he proj disc simple zeros mem coords h₀ p₀ near
    π (log q) sec orig pole Uₐ U₀ U₁ s' t' w' hs' ht' hw'
    (fun y hy hq' => cover y hy (mt add_eq_zero_iff_eq_neg.mp hq')) hzero hpole ca cb cc
  have nonzero : ∀ a z, proj z = baseMap a → a ≠ 0 → S z ≠ 0 := by
    intro b z h₁ h₂ h₃
    exact h₂ (emb (by rw [← h₁,(zeros z).mp h₃,map_zero]))
  refine ⟨hs',?_⟩
  exact markedThreeFull D q φ π (vectorOpenMap C Uₐ) s' hs' p hp κ mark inj hm fieldCover
    disc simple log realize h fund baseMap proj lift nonzero hq inc hk pC κC hi base per sec
    (fun z => pb _) ca sq zeros orig pole pt pw norm (markedPivotParam e)
    (markedPivotParam_eq e proj mem coords) cont U₀ U₁ hzero hpole positive negative O hO a ha charts
#print axioms markedFixedCartierFull
end Q484.HeightFull

