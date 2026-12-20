import Q484.HeightFull.MarkedUnitThreeGlobal
import Q484.HeightFull.MarkedUnitPivotParam
import Q484.HeightFull.MarkedThreeCharts
import Q484.HeightFull.MarkedFieldCover
import Q484.HeightFull.ActionCartierLine
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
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
theorem markedLineGlobal [Infinite H] {A : Type} [AddCommGroup A]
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
    (hpC : ∀ y, (pC y).toMul = y.toMul ≫ π)
    (Uₐ U₀ U₁ : C.variety.left.Opens)
    (hzero : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₀)
    (hpole : (-proj (log q)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁)
    (cover : ∀ a : E, a ≠ 0 → a + proj (log q) ≠ 0 → a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ)
    (o : Over.mk (𝟙 (Spec (.of K))) ⟶ vectorOpen C U₀) (ho : o ≫ vectorOpenMap C U₀ = 1)
    {L : Over C.variety.left} {zero : C.variety.left ⟶ L.left}
    (i : Over.mk π.left ⟶ L) [IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (charts : ∀ y : C.variety.left, ∃ O : C.variety.left.Opens, y ∈ O ∧ LineChart L zero O)
    (eU : 𝔸(Unit; Uₐ.toScheme) ⟶ L.left) [IsOpenImmersion eU]
    (hU : eU ≫ L.hom = (𝔸(Unit; Uₐ.toScheme) ↘ Uₐ.toScheme) ≫ Uₐ.ι)
    (zU : homOfVector (𝟙 Uₐ.toScheme) (fun _ : Unit => 0) ≫ eU = Uₐ.ι ≫ zero)
    (eV : 𝔸(Unit; U₀.toScheme) ⟶ L.left) [IsOpenImmersion eV]
    (hV : eV ≫ L.hom = (𝔸(Unit; U₀.toScheme) ↘ U₀.toScheme) ≫ U₀.ι)
    (zV : homOfVector (𝟙 U₀.toScheme) (fun _ : Unit => 0) ≫ eV = U₀.ι ≫ zero)
    (eW : 𝔸(Unit; U₁.toScheme) ⟶ L.left) [IsOpenImmersion eW]
    (hW : eW ≫ L.hom = (𝔸(Unit; U₁.toScheme) ↘ U₁.toScheme) ≫ U₁.ι)
    (zW : homOfVector (𝟙 U₁.toScheme) (fun _ : Unit => 0) ≫ eW = U₁.ι ≫ zero)
    (coord : (Spec (.of ℂ) ⟶ L.left) → ℂ)
    (vinj : ∀ y z : G, pC y = pC z → coord (y.toMul.left ≫ i.left) = coord (z.toMul.left ≫ i.left) →
      y.toMul.left ≫ i.left = z.toMul.left ≫ i.left)
    (nz : ∀ y : G, coord (y.toMul.left ≫ i.left) ≠ 0)
    (linear : ∀ y : G, ∃ c : ℂ, ∀ z : G, pC z = 0 →
      coord ((y+z).toMul.left ≫ i.left) = c * coord (z.toMul.left ≫ i.left))
    (axis : ∀ l : ℂˣ, coord ((chartInclusion pC κC (Additive.ofMul l)).toMul.left ≫ i.left) = l)
    (pos : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₀,
      coord (homOfVector (vectorOpenPoint C Uₐ a h).left (fun _ : Unit => 1) ≫ eU) =
      coord (homOfVector (vectorOpenPoint C U₀ a k).left (fun _ : Unit => 1) ≫ eV) * markedPivotParam e a)
    (neg : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Uₐ, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U₁,
      coord (homOfVector (vectorOpenPoint C Uₐ a h).left (fun _ : Unit => 1) ≫ eU) * markedPivotParam e (a+proj (log q)) =
      coord (homOfVector (vectorOpenPoint C U₁ a k).left (fun _ : Unit => 1) ≫ eW)) :
    ∃ (sT : vectorOpen C Uₐ ⟶ T), sT ≫ π = vectorOpenMap C Uₐ ∧
    ∃ (sF : H → V) (hsF : ∀ a, p (sF a) = a)
      (hμ : ∀ a b, κ ⟨sF a + sF b - sF (a+b), by
        change p _ = 0; rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = D.μ (φ a) (φ b) q),
      ∀ b, b ≠ 0 → b ≠ mark → b ≠ -mark →
        ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C Uₐ,
          u ≫ vectorOpenMap C Uₐ = b.toMul ∧ u ≫ sT = (sF b).toMul := by
  haveI : IsOpenImmersion (vectorOpenMap C Uₐ).left := inferInstanceAs (IsOpenImmersion Uₐ.ι)
  have surjC : Function.Surjective pC := by
    have sectionAt (O : C.variety.left.Opens) (a : E)
        (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O)
        (s : vectorOpen C O ⟶ T) (hs : s ≫ π = vectorOpenMap C O) : ∃ y, pC y = a := by
      refine ⟨Additive.ofMul (vectorOpenPoint C O a ha ≫ s),?_⟩
      apply Additive.toMul.injective
      rw [hpC]
      change (vectorOpenPoint C O a ha ≫ s) ≫ π = a.toMul
      rw [Category.assoc,hs,vectorOpenPoint_fac]
    intro a
    by_cases h₁ : a = 0
    · exact ⟨0,(map_zero pC).trans h₁.symm⟩
    by_cases h₂ : a + proj (log q) = 0
    · obtain ⟨w,hw,_⟩ := action_unit_eval C π i complement charts eW hW zW
      exact sectionAt U₁ a (by rw [add_eq_zero_iff_eq_neg.mp h₂]; exact hpole) w hw
    obtain ⟨s,hs,_⟩ := action_unit_eval C π i complement charts eU hU zU
    exact sectionAt Uₐ a (cover a h₁ h₂) s hs
  obtain ⟨s',t',w',hs',ht',hw',sec,orig,pole,pb,pt,pw,norm,ca,cb,cc,positive,negative⟩ :=
    actionCartierLine π pC hpC surjC κC (proj (log q)) (markedPivotParam e) Uₐ U₀ U₁ cover o ho
      i complement charts eU hU zU eV hV zV eW hW zW coord vinj nz linear axis pos neg
  have fieldCover := markedFieldCover φ inj mark q hm baseMap emb base _ (lift q) Uₐ cover
  have cont := markedUniformContinuous e he proj disc simple zeros mem coords h₀ p₀ near
  obtain ⟨O,hO,a,ha,charts⟩ := markedThreeCharts e he proj disc simple zeros mem coords h₀ p₀ near
    π (log q) sec orig pole Uₐ U₀ U₁ s' t' w' hs' ht' hw'
    (fun y hy hq' => cover y hy (mt add_eq_zero_iff_eq_neg.mp hq')) hzero hpole ca cb cc
  have nonzero : ∀ a z, proj z = baseMap a → a ≠ 0 → S z ≠ 0 := by
    intro b z h₁ h₂ h₃
    exact h₂ (emb (by rw [← h₁,(zeros z).mp h₃,map_zero]))
  refine ⟨s',hs',?_⟩
  exact markedThreeGlobal D q φ π (vectorOpenMap C Uₐ) s' hs' p hp κ mark inj hm fieldCover
    disc simple log realize h fund baseMap proj lift nonzero hq inc hk pC κC hi base per sec
    (fun z => pb _) ca sq zeros orig pole pt pw norm (markedPivotParam e)
    (markedPivotParam_eq e proj mem coords) cont U₀ U₁ hzero hpole positive negative O hO a ha charts
#print axioms markedLineGlobal
end Q484.HeightFull

