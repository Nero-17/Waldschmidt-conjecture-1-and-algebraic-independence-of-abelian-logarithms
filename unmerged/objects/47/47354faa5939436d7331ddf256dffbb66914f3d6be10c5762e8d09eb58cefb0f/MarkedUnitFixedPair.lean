import Q484.HeightFull.ActionNormalize
import Q484.HeightFull.MarkedUnitKernelRead
import Q484.HeightFull.VectorOpenPoint
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
local notation "E" => C.pointsOver ℂ
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
local notation "D" => Over.mk (fieldSpecMap K ℂ)

theorem markedFixedPair
    (π : T ⟶ C.variety) [IsMonHom π]
    (pC : G →+ E) (hp : ∀ y, (pC y).toMul = y.toMul ≫ π)
    (surj : Function.Surjective pC) (κ : pC.ker ≃+ Additive ℂˣ)
    (q : E) (p : E → ℂ)
    (U V W : C.variety.left.Opens)
    (cover : ∀ a : E, a ≠ 0 → a + q ≠ 0 → a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (o : Over.mk (𝟙 (Spec (.of K))) ⟶ vectorOpen C V) (ho : o ≫ vectorOpenMap C V = 1)
    (s : vectorOpen C U ⟶ T) (t : vectorOpen C V ⟶ T) (w : vectorOpen C W ⟶ T)
    (hs : s ≫ π = vectorOpenMap C U) (ht : t ≫ π = vectorOpenMap C V)
    (hw : w ≫ π = vectorOpenMap C W)
    (val : G → ℂ) (inj : ∀ y z, pC y = pC z → val y = val z → y = z)
    (mul : ∀ y z, pC z = 0 → val (y + z) = val y * val z)
    (axis : ∀ l : ℂˣ, val (chartInclusion pC κ (Additive.ofMul l)) = l)
    (pos : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V,
      p a ≠ 0 ∧ val (Additive.ofMul (vectorOpenPoint C U a h ≫ s)) =
        val (Additive.ofMul (vectorOpenPoint C V a k ≫ t)) * p a)
    (neg : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U, ∀ k : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W,
      p (a+q) ≠ 0 ∧ val (Additive.ofMul (vectorOpenPoint C U a h ≫ s)) * p (a+q) =
        val (Additive.ofMul (vectorOpenPoint C W a k ≫ w))) :
    let s' := actionNormalize s (o ≫ t)
    ∃ (t' : vectorOpen C V ⟶ T) (w' : vectorOpen C W ⟶ T),
      s' ≫ π = vectorOpenMap C U ∧ t' ≫ π = vectorOpenMap C V ∧ w' ≫ π = vectorOpenMap C W ∧
      ∃ b origin pole : E → G, (∀ a, pC (b a) = a) ∧ (∀ a, pC (origin a) = a) ∧
      (∀ a, pC (pole a) = a) ∧ origin 0 = 0 ∧
      (∀ u : D ⟶ vectorOpen C U, b (Additive.ofMul (u ≫ vectorOpenMap C U)) = Additive.ofMul (u ≫ s')) ∧
      (∀ u : D ⟶ vectorOpen C V, origin (Additive.ofMul (u ≫ vectorOpenMap C V)) = Additive.ofMul (u ≫ t')) ∧
      (∀ u : D ⟶ vectorOpen C W, pole (Additive.ofMul (u ≫ vectorOpenMap C W)) = Additive.ofMul (u ≫ w')) ∧
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V → a ≠ 0 → a + q ≠ 0 →
        ∃ l : ℂˣ, b a = origin a + chartInclusion pC κ (Additive.ofMul l) ∧ (l : ℂ) = p a) ∧
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W → a ≠ 0 → a + q ≠ 0 →
        ∃ l : ℂˣ, b a = pole a + chartInclusion pC κ (Additive.ofMul l) ∧ (l : ℂ) * p (a + q) = 1) := by
  intro s'
  have hc : (o ≫ t) ≫ π = 1 := by rw [Category.assoc, ht, ho]
  haveI : IsOpenImmersion (vectorOpenMap C U).left := inferInstanceAs (IsOpenImmersion U.ι)
  haveI : IsOpenImmersion (vectorOpenMap C V).left := inferInstanceAs (IsOpenImmersion V.ι)
  haveI : IsOpenImmersion (vectorOpenMap C W).left := inferInstanceAs (IsOpenImmersion W.ι)
  refine ⟨_, _, action_normalize_section π _ s hs _ hc, action_normalize_section π _ t ht _ hc,
    action_normalize_section π _ w hw _ hc, ?_⟩
  obtain ⟨b,pb,cb,eb⟩ := action_normalize_choice π _ s hs pC hp surj _ hc
  obtain ⟨r,pr,cr,er⟩ := action_normalize_choice π _ t ht pC hp surj _ hc
  obtain ⟨d,pd,cd,ed⟩ := action_normalize_choice π _ w hw pC hp surj _ hc
  refine ⟨b,r,d,pb,pr,pd,?_,cb,cr,cd,?_,?_⟩
  · have hh := cr (fieldPointArrow K ℂ ≫ o)
    rw [Category.assoc,ho,MonObj.comp_one] at hh
    exact hh.trans (action_normalize_origin t o)
  · intro a hk ha hq
    have hu := cover a ha hq
    obtain ⟨hn,he⟩ := pos a hu hk
    let l : ℂˣ := Units.mk0 (p a) hn
    refine ⟨l,?_,rfl⟩
    have h1 := eb (vectorOpenPoint C U a hu)
    have h2 := er (vectorOpenPoint C V a hk)
    rw [vectorOpenPoint_fac] at h1 h2
    change b a = _ at h1
    change r a = _ at h2
    rw [h1,h2,sub_add_eq_add_sub]
    apply congrArg (fun y : G => y - restrictPoints T (fieldPointArrow K ℂ) (Additive.ofMul (o ≫ t)))
    have iz : pC (chartInclusion pC κ (Additive.ofMul l)) = 0 := (κ.symm (Additive.ofMul l)).property
    apply inj
    · rw [map_add,iz,add_zero]
      apply Additive.toMul.injective
      rw [hp,hp]
      change (vectorOpenPoint C U a hu ≫ s) ≫ π = (vectorOpenPoint C V a hk ≫ t) ≫ π
      rw [Category.assoc,hs,Category.assoc,ht,vectorOpenPoint_fac,vectorOpenPoint_fac]
    · rw [mul _ _ iz,axis]
      exact he
  · intro a hk ha hq
    have hu := cover a ha hq
    obtain ⟨hn,he⟩ := neg a hu hk
    let l : ℂˣ := (Units.mk0 (p (a+q)) hn)⁻¹
    refine ⟨l,?_,inv_mul_cancel₀ hn⟩
    have h1 := eb (vectorOpenPoint C U a hu)
    have h2 := ed (vectorOpenPoint C W a hk)
    rw [vectorOpenPoint_fac] at h1 h2
    change b a = _ at h1
    change d a = _ at h2
    rw [h1,h2,sub_add_eq_add_sub]
    apply congrArg (fun y : G => y - restrictPoints T (fieldPointArrow K ℂ) (Additive.ofMul (o ≫ t)))
    have iz : pC (chartInclusion pC κ (Additive.ofMul l)) = 0 := (κ.symm (Additive.ofMul l)).property
    apply inj
    · rw [map_add,iz,add_zero]
      apply Additive.toMul.injective
      rw [hp,hp]
      change (vectorOpenPoint C U a hu ≫ s) ≫ π = (vectorOpenPoint C W a hk ≫ w) ≫ π
      rw [Category.assoc,hs,Category.assoc,hw,vectorOpenPoint_fac,vectorOpenPoint_fac]
    · rw [mul _ _ iz,axis]
      exact (eq_mul_inv_iff_mul_eq₀ hn).mpr he
#print axioms markedFixedPair
end Q484.HeightFull

