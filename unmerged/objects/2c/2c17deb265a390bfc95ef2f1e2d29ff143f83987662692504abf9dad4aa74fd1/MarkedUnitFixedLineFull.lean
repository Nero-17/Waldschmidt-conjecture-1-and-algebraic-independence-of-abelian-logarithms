import Q484.HeightFull.MarkedUnitThreeFull
import Q484.HeightFull.MarkedUnitPivotParam
import Q484.HeightFull.MarkedThreeCharts
import Q484.HeightFull.MarkedFieldCoverFull
import Q484.HeightFull.ActionCartierLine
import Q484.HeightFull.MarkedUnitFixedCartierFull
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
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
theorem markedFixedLineFull [Infinite H] {A : Type} [AddCommGroup A]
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
    let sT := actionNormalize (action_local_over_unit π i complement charts eU hU zU).exists.choose
      (o ≫ (action_local_over_unit π i complement charts eV hV zV).exists.choose)
    sT ≫ π = vectorOpenMap C Uₐ ∧
    ∃ (sF : H → V) (hsF : ∀ a, p (sF a) = a)
      (hμ : ∀ a b, κ ⟨sF a + sF b - sF (a+b), by
        change p _ = 0; rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = D.μ (φ a) (φ b) q),
      ∀ b, b ≠ 0 → b ≠ -mark →
        ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C Uₐ,
          u ≫ vectorOpenMap C Uₐ = b.toMul ∧ u ≫ sT = (sF b).toMul := by
  intro sT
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
  let s := (action_local_over_unit π i complement charts eU hU zU).exists.choose
  let t := (action_local_over_unit π i complement charts eV hV zV).exists.choose
  obtain ⟨hs,ks⟩ := (action_local_over_unit π i complement charts eU hU zU).exists.choose_spec
  obtain ⟨ht,kt⟩ := (action_local_over_unit π i complement charts eV hV zV).exists.choose_spec
  have es (u : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen C Uₐ) :
      (u ≫ s).left ≫ i.left = homOfVector u.left (fun _ : Unit => 1) ≫ eU := by
    let v : Spec (.of ℂ) ⟶ Uₐ.toScheme := u.left
    change (v ≫ s.left) ≫ i.left = homOfVector v (fun _ : Unit => 1) ≫ eU
    change s.left ≫ i.left = _ at ks
    rw [Category.assoc,ks,← Category.assoc,comp_homOfVector,Category.comp_id]
    simp only [Function.comp_def,map_one]
  have et (u : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen C U₀) :
      (u ≫ t).left ≫ i.left = homOfVector u.left (fun _ : Unit => 1) ≫ eV := by
    let v : Spec (.of ℂ) ⟶ U₀.toScheme := u.left
    change (v ≫ t.left) ≫ i.left = homOfVector v (fun _ : Unit => 1) ≫ eV
    change t.left ≫ i.left = _ at kt
    rw [Category.assoc,kt,← Category.assoc,comp_homOfVector,Category.comp_id]
    simp only [Function.comp_def,map_one]
  obtain ⟨w,hw,ew⟩ := action_unit_eval C π i complement charts eW hW zW
  let val : G → ℂ := fun y => coord (y.toMul.left ≫ i.left)
  refine markedFixedCartierFull D q φ π p hp κ mark inj hm disc simple log realize h fund baseMap proj
    lift emb hq inc hk pC κC hi base per sq zeros e he mem coords h₀ p₀ near hpC surjC Uₐ U₀ U₁
    hzero hpole cover o ho s t w hs ht hw val ?_ ?_ axis ?_ ?_
  · intro y z h e
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    exact (cancel_mono i.left).mp (vinj y z h e)
  · intro y z hz
    obtain ⟨c,hc⟩ := linear y
    have h0 : val 0 = 1 := by
      have h := axis 1
      change val (chartInclusion pC κC 0) = 1 at h
      rwa [map_zero] at h
    have he : val (y+0) = c * val 0 := hc 0 (map_zero _)
    rw [add_zero,h0,mul_one] at he
    rw [he]
    exact hc z hz
  · intro a h k
    have eq := pos a h k
    rw [← es,← et] at eq
    refine ⟨?_,eq⟩
    intro e
    rw [e,mul_zero] at eq
    exact nz (Additive.ofMul (vectorOpenPoint C Uₐ a h ≫ s)) eq
  · intro a h k
    have eq := neg a h k
    rw [← es,← ew] at eq
    refine ⟨?_,eq⟩
    intro e
    rw [e,mul_zero] at eq
    exact nz (Additive.ofMul (vectorOpenPoint C U₁ a k ≫ w)) eq.symm
#print axioms markedFixedLineFull
end Q484.HeightFull


