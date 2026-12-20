import Q484.HeightFull.ActionPolarCoord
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






theorem actionPolarFinite (π : T ⟶ C.variety) [IsMonHom π]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (e : C.variety.left ⟶ space (Fin 3) K)
    (r : E)
    (hn : r ≠ 0)
    (inc : schemeTorus K Unit ⟶ T)
    [hinc : IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from inc)]
    (hzero : inc ≫ π = 1)
    (ker : ∀ (X : Over (Spec (.of K))) (y : X ⟶ T), y ≫ π = 1 →
      ∃! z : X ⟶ schemeTorus K Unit, z ≫ inc = y)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (i : Over.mk π.left ⟶ L) [hi : IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (fiber : ∀ a : E, ℂ ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (zeroEq : ∀ a, (fiber a 0).val = a.toMul.left ≫ zero)
    (act : ∀ y : G, ∀ a (v : ℂ), y.toMul.left ≫ i.left = (fiber a v).val →
      ∀ l : ℂˣ, (y + Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc)).toMul.left ≫ i.left =
        (fiber a ((l : ℂ) * v)).val)
    (P : C.variety.left.Opens) (hP : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P)
    (nz : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P → a ≠ 0 → markedPivotParam e a ≠ 0)

    (U A B : C.variety.left.Opens)
    (hu : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U ↔ a ≠ 0 ∧ a+r ≠ 0)
    (ha : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ A ↔
      a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P ∧ a+r ≠ 0)
    (hb : ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ B ↔
      (a+r).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P ∧ a ≠ 0)
    (cover : ∀ y : C.variety.left, y ∈ U ∨ y ∈ A ∨ y ∈ B)
    (u : ActionPolarFrame (C:=C) L zero U (fun a _ => (fiber a 1).val))
    (v : ActionPolarFrame (C:=C) L zero A (fun a _ => (fiber a (1 / polarGenerator e true a)).val))
    (w : ActionPolarFrame (C:=C) L zero B (fun a _ => (fiber a (polarGenerator e true (a+r))).val)) :
    ∃ m : ActionMilneModel π e r, m.inc = inc ∧ m.Uₐ = U ∧ m.L = L ∧ HEq m.i i ∧ HEq m.eU u.chart := by
  have h₀ := (ha 0).mpr ⟨hP,by simpa using hn⟩
  have h₁ := (hb (-r)).mpr ⟨by simpa using hP,neg_ne_zero.mpr hn⟩
  have charts : ∀ y : C.variety.left, ∃ O : C.variety.left.Opens, y ∈ O ∧ LineChart L zero O := by
    intro y
    rcases cover y with h | h | h
    · exact ⟨U,h,u.chart,u.imm,u.overEq,u.origin⟩
    · exact ⟨A,h,v.chart,v.imm,v.overEq,v.origin⟩
    · exact ⟨B,h,w.chart,w.imm,w.overEq,w.origin⟩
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

  let M := fun _ : E => ℂ
  have dim : ∀ a, Module.finrank ℂ (M a) = 1 := fun _ => Module.finrank_self ℂ
  let raw := fun a (v : M a) => (fiber a v).val
  have inj := actionPolarFiberInj (C:=C) (L:=L) raw (fun a y => (fiber a y).property)
    (fun a _ _ h => (fiber a).injective (Subtype.ext h))
  have rep := actionPolarFiberRep π i complement raw (fun a z hz =>
    ⟨(fiber a).symm ⟨z,hz⟩,congrArg Subtype.val ((fiber a).apply_symm_apply ⟨z,hz⟩)⟩) zeroEq
  obtain ⟨one,mul,prod,axis⟩ := actionPolarProduct π inc L i M dim raw inj rep act
  letI := u.imm
  letI := v.imm
  letI := w.imm
  refine ⟨⟨inc,lineBase _,actionPolarPullback π inc hzero ker,U,A,B,h₀,h₁,
    fun a h k => (hu a).mpr ⟨h,k⟩,L,zero,i,complement,charts,
    u.chart,u.overEq,u.origin,v.chart,v.overEq,v.origin,w.chart,w.overEq,w.origin,

    M,dim,raw,inj,one,rep,mul,prod,axis,M,M,fun _ => LinearMap.id,?_,?_⟩,rfl,rfl,rfl,HEq.rfl,HEq.rfl⟩
  · intro a h k
    have hn' := ((hu a).mp h).1
    refine ⟨LinearEquiv.refl ℂ ℂ,f true a ((ha a).mp k).1,1,?_,u.eval a h,?_⟩
    · change 1 * polarGenerator e true a = _
      simp [polarGenerator,hn']
    · exact v.eval a k
  · intro a h k
    have hn' := ((hu a).mp h).2
    refine ⟨LinearMap.id,LinearEquiv.refl ℂ ℂ,polarGenerator e true (a+r),?_,u.eval a h,w.eval a k⟩
    change polarGenerator e true (a+r) = _
    simp [polarGenerator,hn']
#print axioms actionPolarFinite
end Q484.HeightFull
