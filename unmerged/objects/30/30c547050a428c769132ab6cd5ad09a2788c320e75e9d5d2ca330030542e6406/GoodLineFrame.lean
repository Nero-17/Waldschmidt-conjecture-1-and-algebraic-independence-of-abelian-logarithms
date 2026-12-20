import Q484.HeightFull.GoodLineCoord
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height
open Q484.Geometry IntegralTorus
attribute [local instance] weierstrassKernelUnits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {S B U : Over (Spec (.of K))} [GrpObj S] [IsCommMonObj S] [GrpObj B] [IsCommMonObj B]
theorem goodLineFrame (W : WeierstrassCurve.Affine K)
    {A E F : Type} [AddCommGroup A] [AddCommGroup E] [AddCommGroup F]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ A)
    (f : S ⟶ B) [IsMonHom f]
    (sections : ∀ y : B.left, ∃ V : B.left.Opens, y ∈ V ∧
      ∃ s : V.toScheme ⟶ S.left, s ≫ f.left = V.ι)
    (incl : schemeTorus K Unit ⟶ S)
    {t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))}
    (sq : IsPullback incl t f 1)
    (b : U ⟶ B) [Mono b] (s : U ⟶ S) (hs : s ≫ f = b)
    (embed : schemePoints S (Over.mk (fieldSpecMap K L)) →+ E)
    (base : E →+ F) (exp : ℂ →+ F) (toC : A →+ F)
    (compat : ∀ y, base (embed y) = toC (identify (mapFieldPoints (L := L) f y)))
    (value : E → ℂ → ℂ) (unit : value 0 0 = 1)
    (axis : ∀ m : Additive Lˣ, value (embed (Additive.ofMul
      (unitPoint K L Unit (fun _ => m) ≫ incl))) 0 = algebraMap L ℂ (m.toMul : L))
    (D : ℂ → ℂ → ℂ)
    (mulValue : ∀ y x z w, exp z = base y → exp w = base x →
      value (y+x) (z+w) = value y z * value x w * D z w)
    (H : ℂ → ℂ) (formula : ∀ (u : Over.mk (fieldSpecMap K L) ⟶ U) z,
      exp z = toC (identify (Additive.ofMul (u ≫ b))) →
      value (embed (Additive.ofMul (u ≫ s))) z = H z)
    (c : L) :
    ∃ coord : schemePoints S (Over.mk (fieldSpecMap K L)) → L,
      (∀ x (a : Lˣ), coord (x + Additive.ofMul
        (unitPoint K L Unit (fun _ => Additive.ofMul a) ≫ incl)) = coord x * (a : L)) ∧
      (∀ x, (¬ ∃ u : Over.mk (fieldSpecMap K L) ⟶ U, x.toMul ≫ f = u ≫ b) → coord x = 0) ∧
      (∀ (u : Over.mk (fieldSpecMap K L) ⟶ U), coord (Additive.ofMul (u ≫ s)) = c) ∧
      (∀ x (u : Over.mk (fieldSpecMap K L) ⟶ U) z, x.toMul ≫ f = u ≫ b →
        exp z = toC (identify (Additive.ofMul (u ≫ b))) →
        algebraMap L ℂ (coord x) * H z = algebraMap L ℂ c * value (embed x) z) := by
  have mul := goodLineMul f incl sq embed base exp
    (fun y hy => by rw [compat, hy, map_zero, map_zero]) value unit axis D mulValue
  obtain ⟨i,hi,_,inj,ker,_⟩ := single_kernel_fields W identify f sections incl t sq mul
  let p := identify.toAddMonoidHom.comp (mapFieldPoints (L := L) f)
  let q := fun u : Over.mk (fieldSpecMap K L) ⟶ U => identify (Additive.ofMul (u ≫ b))
  let r := fun u : Over.mk (fieldSpecMap K L) ⟶ U => Additive.ofMul (u ≫ s)
  have hq : Function.Injective q := by
    intro u v h
    exact (cancel_mono b).mp (congrArg Additive.toMul (identify.injective h))
  have hr (u) : p (r u) = q u := by
    apply congrArg identify
    apply Additive.toMul.injective
    change (u ≫ s) ≫ f = u ≫ b
    rw [Category.assoc,hs]
  obtain ⟨coord,law,val,out,dec⟩ := goodLineCoord p i inj ker q hq r hr c
  refine ⟨coord,?_,?_,?_,?_⟩
  · intro x a
    rw [← hi]
    exact law x a
  · intro x h
    apply out
    rintro ⟨u,hu⟩
    exact h ⟨u,congrArg Additive.toMul (identify.injective hu)⟩
  · intro u
    simpa [r] using val u 0
  · intro x u z hx hz
    have hp : p x = q u := congrArg identify (Additive.toMul.injective hx)
    obtain ⟨m,rfl,hc⟩ := dec x u hp
    have hz' : exp z = base (embed (r u)) := by
      rw [compat]
      exact hz.trans (congrArg toC (hr u).symm)
    have hm : exp 0 = base (embed (i m)) := by
      rw [compat, (ker _).mpr ⟨m,rfl⟩,map_zero,map_zero]
    have hax : value (embed (i m)) 0 = algebraMap L ℂ (m.toMul : L) := by
      have he := axis m
      rw [← hi] at he
      exact he
    have hu := mulValue _ 0 _ 0 hz' (by simp)
    rw [add_zero,add_zero,unit,mul_one] at hu
    have hv := mulValue _ _ _ _ hz' hm
    rw [add_zero,hax,mul_right_comm,← hu] at hv
    have hf : value (embed (r u)) z = H z := formula u z hz
    rw [hc,map_mul,map_add,hv,hf]
    ring

end Q484.Height
