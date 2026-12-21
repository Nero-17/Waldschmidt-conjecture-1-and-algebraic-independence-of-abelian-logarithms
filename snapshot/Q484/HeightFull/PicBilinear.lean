import Q484.HeightFull.PicSourceScalar
import Q484.HeightFull.ActionPolarFiber
import Q484.HeightFull.ActionPolarHomCoord
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] {C : AbelianVariety K}
    {T : Over (Spec (CommRingCat.of K))} [GrpObj T] [IsCommMonObj T]
    [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))

/-- For a punctured line the multiplicative action of the kernel already
determines the entire bilinear action of the fibre over the origin. -/
theorem picBilinearOfScalar (π : T ⟶ C.variety) [IsMonHom π]
    (inc : schemeTorus K Unit ⟶ T)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (i : Over.mk π.left ⟶ L) [IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (r : E) (M : E → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (basis : ∀ a : E, M a ≃ₗ[ℂ] ℂ)
    (vec : ∀ a : E, (M a →ₗ[ℂ] M (a + r)) ≃
      {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (zeroEq : ∀ a, (vec a 0).val = a.toMul.left ≫ zero)
    (scalar : ∀ y : G, ∀ (a : E) (v : M a →ₗ[ℂ] M (a+r)),
      y.toMul.left ≫ i.left = (vec a v).val → ∀ l : ℂˣ,
      (y.toMul * (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc)).left ≫ i.left =
        (vec a ((l : ℂ) • v)).val) :
    Nonempty (ActionPolarBilinear (C:=C) π inc L i r M vec) := by
  let raw := fun (a : E) (v : M a →ₗ[ℂ] M (a+r)) => (vec a v).val
  have rep := actionPolarFiberRep (M:=fun a => M a →ₗ[ℂ] M (a+r)) π i complement raw
    (fun a z hz => ⟨(vec a).symm ⟨z,hz⟩,congrArg Subtype.val ((vec a).apply_symm_apply ⟨z,hz⟩)⟩)
    zeroEq
  obtain ⟨v₀,hv₀,hzero⟩ := rep 0 0 (map_zero _)
  let e := actionPolarHomCoord (basis 0) (basis (0+r))
  have hn : e.symm v₀ ≠ 0 := (map_ne_zero_iff e.symm e.symm.injective).mpr hv₀
  let coord := (LinearEquiv.smulOfNeZero ℂ ℂ (e.symm v₀) hn).trans e
  have co (t : ℂ) : coord t = t • v₀ := by
    change e (e.symm v₀ * t) = _
    rw [mul_comm, ← smul_eq_mul, map_smul, LinearEquiv.apply_symm_apply]
  have ker (l : ℂˣ) :
      (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc).left ≫ i.left =
        (vec 0 (coord (l : ℂ))).val := by
    rw [co]
    have h := scalar 0 0 v₀ hzero l
    change ((1 : Over.mk (fieldSpecMap K ℂ) ⟶ T) * _).left ≫ i.left = _ at h
    rwa [one_mul] at h
  refine ⟨picSourceBilinear π inc L i r M vec coord ?_ ker ?_⟩
  · rw [co, one_smul]
    exact hzero
  intro y z a v w hy hz
  have hw : w ≠ 0 := by
    intro he
    rw [he,zeroEq] at hz
    have hm : i.left (z.left (⊥ : PrimeSpectrum ℂ)) ∈ Set.range i.left := ⟨_,rfl⟩
    rw [complement] at hm
    exact hm ⟨(0 : E).toMul.left (⊥ : PrimeSpectrum ℂ),
      congrArg (fun g : Spec (.of ℂ) ⟶ L.left => g (⊥ : PrimeSpectrum ℂ)) hz.symm⟩
  let l : ℂˣ := Units.mk0 (coord.symm w) ((map_ne_zero_iff coord.symm coord.symm.injective).mpr hw)
  have hker := ker l
  change _ = (vec 0 (coord (coord.symm w))).val at hker
  rw [LinearEquiv.apply_symm_apply] at hker
  have heq : z = unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc := by
    apply Over.OverMorphism.ext
    exact (cancel_mono i.left).mp (hz.trans hker.symm)
  rw [heq]
  exact scalar y a v hy l

#print axioms picBilinearOfScalar
end Q484.HeightFull
