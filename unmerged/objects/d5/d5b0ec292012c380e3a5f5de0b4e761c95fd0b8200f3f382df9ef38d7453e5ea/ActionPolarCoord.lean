import Q484.HeightFull.ActionPolarModel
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





noncomputable def polarGenerator (e : C.variety.left ⟶ space (Fin 3) K) (b : Bool) (a : E) : ℂ :=
  if b ∧ a ≠ 0 then markedPivotParam e a else 1

theorem actionPolarCoord (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K)
    (x : schemePoints C.variety (Over.mk (𝟙 (Spec (.of K))))) (r : E)
    (hr : restrictPoints C.variety (fieldPointArrow K ℂ) x = r) (hn : r ≠ 0)
    (inc : schemeTorus K Unit ⟶ T)
    [hinc : IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from inc)]
    (hzero : inc ≫ π = 1)
    (ker : ∀ (X : Over (Spec (.of K))) (y : X ⟶ T), y ≫ π = 1 →
      ∃! z : X ⟶ schemeTorus K Unit, z ≫ inc = y)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (i : Over.mk π.left ⟶ L) [hi : IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (charts : ∀ y : C.variety.left, ∃ O : C.variety.left.Opens, y ∈ O ∧ LineChart L zero O)

    (fiber : ∀ a : E, ℂ ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (zeroEq : ∀ a, (fiber a 0).val = a.toMul.left ≫ zero)
    (act : ∀ y : G, ∀ a (v : ℂ), y.toMul.left ≫ i.left = (fiber a v).val →
      ∀ l : ℂˣ, (y + Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc)).toMul.left ≫ i.left =
        (fiber a ((l : ℂ) * v)).val)
    (P : C.variety.left.Opens) (hP : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P)
    (nz : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P → a ≠ 0 → markedPivotParam e a ≠ 0)
    (frames : ∀ (U : C.variety.left.Opens) (b c : Bool)
      (_ : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U →
        polarDomain (C:=C) P b a ∧ polarDomain (C:=C) P c (a+r)),
      Nonempty (ActionPolarFrame (C:=C) L zero U (fun a _ =>
        (fiber a (polarGenerator e c (a+r) / polarGenerator e b a)).val))) :
    Nonempty (ActionMilneModel π e r) := by
  have gen (b : Bool) (a : E) (h : polarDomain (C:=C) P b a) : polarGenerator e b a ≠ 0 := by
    unfold polarGenerator
    split
    · rename_i hk
      obtain ⟨rfl,hn⟩ := hk
      exact nz a h hn
    · exact one_ne_zero
  let f (b : Bool) (a : E) (h : polarDomain (C:=C) P b a) : ℂ ≃ₗ[ℂ] ℂ :=
    { toFun := fun z => z / polarGenerator e b a
      invFun := fun z => z * polarGenerator e b a
      map_add' := fun x y => add_div x y _
      map_smul' := fun x y => by simp [smul_eq_mul,mul_div_assoc]
      left_inv := fun x => div_mul_cancel₀ x (gen b a h)
      right_inv := fun x => mul_div_cancel_right₀ x (gen b a h) }
  refine actionPolarModel π e x r hr hn inc hzero ker L zero i complement charts (fun _ => ℂ)
    (fun _ => Module.finrank_self ℂ) fiber zeroEq act (fun _ => ℂ)
    (fun _ => LinearMap.id) P hP f ?_ ?_
  · intro a h k
    have ha : a ≠ 0 := h
    change 1 * polarGenerator e true a / polarGenerator e false a = _
    simp [polarGenerator,ha]
  · intro U b c h
    change Nonempty (ActionPolarFrame (C:=C) L zero U (fun a (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U) =>
        (fiber a (1 * polarGenerator e c (a+r) / polarGenerator e b a)).val))
    simpa only [one_mul] using frames U b c h
#print axioms actionPolarCoord
end Q484.HeightFull
