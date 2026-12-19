import Q484.Crystal.TraceKernelQuotientIso
import Q484.Crystal.FullLevel

open CategoryTheory
namespace Q484.Crystal

universe u v
variable {C : Type u} [Category.{v} C] {B X Y K L T : C}

/-- The two special-fibre kernels are compared as objects over X.
The marking consists of actual T-valued points. -/
theorem deuring72_marked_quotient (π : X ⟶ B) (i : K ⟶ X) (j : L ⟶ X)
    (f : X ⟶ Y) (β : X ⟶ X) [Epi f] [Epi β] (OY : B ⟶ Y) (OX : B ⟶ X)
    (h : K ≅ L) (hi : h.hom ≫ j = i)
    (hf : TraceKillsKernel π i f OY) (hg : TraceKillsKernel π j β OX)
    (uf : TraceKillsKernel π i β OX → ∃ a : Y ⟶ X, f ≫ a = β)
    (ug : TraceKillsKernel π j f OY → ∃ b : X ⟶ Y, β ≫ b = f)
    {ℓ : ℕ} [NeZero ℓ] (basis : LevelPlane ℓ → (T ⟶ X))
    (M : LevelPlane ℓ ≃ₗ[ZMod ℓ] LevelPlane ℓ)
    (act : ∀ x, basis x ≫ β = basis (M x)) :
    ∃! e : Y ≅ X, f ≫ e.hom = β ∧
      ∀ x, (basis (M.symm x) ≫ f) ≫ e.hom = basis x := by
  obtain ⟨e,he,unique⟩ := trace_kernel_quotient_iso_epi π i j f β OY OX h hi hf hg uf ug
  refine ⟨e,⟨he,?_⟩,fun a ha => unique a ha.1⟩
  intro x
  rw [Category.assoc,he,act,LinearEquiv.apply_symm_apply]

/-- The local coordinate of the quotient family has zero residual
constant coefficient. The classifying ring map and its compatibility
with the special-fibre moduli point are inputs. -/
theorem deuring72_quotient_parameter
    {A k : Type*} [CommRing A] [Field k] (r : A →+* k)
    (φ : PowerSeries A →+* PowerSeries A)
    {ℓ : ℕ} [NeZero ℓ] (basis : LevelPlane ℓ → (T ⟶ X))
    (b : LevelPlane ℓ → (T ⟶ Y))
    (e : Y ≅ X) (he : ∀ x, b x ≫ e.hom = basis x)
    (classifies : (∃ a : Y ≅ X, ∀ x, b x ≫ a.hom = basis x) →
      (r.comp PowerSeries.constantCoeff).comp φ = r.comp PowerSeries.constantCoeff) :
    ∃ s : PowerSeries A, φ PowerSeries.X = s ∧ r (PowerSeries.constantCoeff s) = 0 := by
  refine ⟨φ PowerSeries.X,rfl,?_⟩
  have eq := DFunLike.congr_fun (classifies ⟨e,he⟩) (PowerSeries.X : PowerSeries A)
  simpa only [RingHom.comp_apply,PowerSeries.constantCoeff_X,map_zero] using eq

theorem deuring72_kernel_to_parameter
    {W : C} (base : X ⟶ W) [Mono base]
    (π : X ⟶ B) (ρ : Y ⟶ B) (i : K ⟶ X) (j : L ⟶ X)
    (f : X ⟶ Y) (β : X ⟶ X) [Epi f] [Epi β] (OY : B ⟶ Y) (OX : B ⟶ X)
    (fp : f ≫ ρ = π) (bp : β ≫ π = π) (fo : OX ≫ f = OY) (bo : OX ≫ β = OX)
    (h : K ≅ L) (hi : h.hom ≫ j ≫ base = i ≫ base)
    (hf : TraceKillsKernel π i f OY) (hg : TraceKillsKernel π j β OX)
    (uf : TraceKillsKernel π i β OX → ∃ a : Y ⟶ X, f ≫ a = β)
    (ug : TraceKillsKernel π j f OY → ∃ b : X ⟶ Y, β ≫ b = f)
    {ℓ : ℕ} [NeZero ℓ] (basis : LevelPlane ℓ → (T ⟶ X))
    (M : LevelPlane ℓ ≃ₗ[ZMod ℓ] LevelPlane ℓ)
    (act : ∀ x, basis x ≫ β = basis (M x))
    {A k : Type*} [CommRing A] [Field k] (r : A →+* k)
    (φ : PowerSeries A →+* PowerSeries A)
    (classifies : ∀ a : Y ≅ X, a.hom ≫ π = ρ → OY ≫ a.hom = OX →
      (∀ x, (basis (M.symm x) ≫ f) ≫ a.hom = basis x) →
      (r.comp PowerSeries.constantCoeff).comp φ = r.comp PowerSeries.constantCoeff) :
    ∃ a : Y ≅ X, f ≫ a.hom = β ∧ a.hom ≫ π = ρ ∧ OY ≫ a.hom = OX ∧
      (∀ x, (basis (M.symm x) ≫ f) ≫ a.hom = basis x) ∧
      r (PowerSeries.constantCoeff (φ PowerSeries.X)) = 0 := by
  have hj : h.hom ≫ j = i := (cancel_mono base).mp (by rw [Category.assoc,hi])
  obtain ⟨a,⟨ha,mark⟩,_⟩ :=
    deuring72_marked_quotient π i j f β OY OX h hj hf hg uf ug basis M act
  have ap : a.hom ≫ π = ρ := (cancel_epi f).mp (by rw [← Category.assoc,ha,bp,fp])
  have ao : OY ≫ a.hom = OX := by rw [← fo,Category.assoc,ha,bo]
  refine ⟨a,ha,ap,ao,mark,?_⟩
  have eq := DFunLike.congr_fun (classifies a ap ao mark) (PowerSeries.X : PowerSeries A)
  simpa only [RingHom.comp_apply,PowerSeries.constantCoeff_X,map_zero] using eq

end Q484.Crystal
