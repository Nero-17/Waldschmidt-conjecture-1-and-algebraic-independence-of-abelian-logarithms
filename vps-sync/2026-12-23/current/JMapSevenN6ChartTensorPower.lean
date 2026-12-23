import Mathlib

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct
namespace Q484.Projection.N6Power
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000

section Ring
variable {R S A B : Type} [CommRing R] [CommRing S] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module S B] (a : ℕ)
open PiTensorProduct

abbrev PowSec (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] :=
  PiTensorProduct R (fun _ : Fin a => A)

def tensorRes (σ : R →+* S) (f : A →+ B) (h : ∀ r x, f (r • x) = σ r • f x) :
    PowSec a R A →+ PowSec a S B :=
  PiTensorProduct.liftAddHom
    (fun p : R × (Fin a → A) => σ p.1 • tprod S (f ∘ p.2))
    (by
      intro r x i hi
      rw [MultilinearMap.map_coord_zero (tprod S) i (show (f ∘ x) i = 0 by simp [hi]), smul_zero])
    (by intro x; simp)
    (by
      intro inst r x i y z
      simp only [Function.comp_update, map_add, MultilinearMap.map_update_add, smul_add])
    (by intro r s x; simp [add_smul])
    (by
      intro inst r x i s
      simp only [Function.comp_update, h, MultilinearMap.map_update_smul, RingHom.id_apply,
        map_mul, mul_smul]
      change σ r • (σ s • tprod S (Function.update (f ∘ x) i ((f ∘ x) i))) = _
      rw [Function.update_eq_self, smul_comm (σ r) (σ s)])

theorem tensorRes_coeff (σ : R →+* S) (f : A →+ B) (h : ∀ r x, f (r • x) = σ r • f x)
    (r : R) (x : Fin a → A) :
    tensorRes a σ f h (tprodCoeff R r x) = σ r • tprod S (f ∘ x) := rfl

theorem tensorRes_pure (σ : R →+* S) (f : A →+ B) (h : ∀ r x, f (r • x) = σ r • f x)
    (x : Fin a → A) :
    tensorRes a σ f h (tprod R x) = tprod S (f ∘ x) := by
  change σ 1 • tprod S (f ∘ x) = _
  rw [map_one, one_smul]

theorem tensorRes_scalar (σ : R →+* S) (f : A →+ B) (h : ∀ r x, f (r • x) = σ r • f x)
    (r : R) (x : PowSec a R A) :
    tensorRes a σ f h (r • x) = σ r • tensorRes a σ f h x := by
  induction x using PiTensorProduct.induction_on' with
  | tprodCoeff s x =>
    rw [smul_tprodCoeff', tensorRes_coeff, tensorRes_coeff, smul_eq_mul, map_mul, mul_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

theorem tensorBasis (v : A) (hv : Function.Bijective (fun r : R => r • v)) :
    Function.Bijective (fun r : R => r • (tprod R (fun _ : Fin a => v) : PowSec a R A)) := by
  let b : R ≃ₗ[R] A := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R A v) hv
  let d := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R (Fin a) R).compLinearMap
    (fun _ => b.symm.toLinearMap))
  have dv : b.symm v = 1 := by
    apply b.injective
    rw [b.apply_symm_apply]
    change v = (1 : R) • v
    rw [one_smul]
  have hd : d (tprod R (fun _ : Fin a => v)) = 1 := by
    simp [d, PiTensorProduct.lift.tprod, dv]
  constructor
  · intro r s h
    have h' := congrArg d h
    simpa only [map_smul, hd, smul_eq_mul, mul_one] using h'
  · intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r y =>
      choose c hc using fun i => hv.2 (y i)
      refine ⟨r * ∏ i, c i, ?_⟩
      have hy : y = fun i => c i • v := funext fun i => (hc i).symm
      change (r * ∏ i, c i) • tprod R (fun _ : Fin a => v) = r • tprod R y
      rw [hy, mul_smul, (tprod R (s := fun _ : Fin a => A)).map_smul_univ c (fun _ => v)]
      simp
    | add x y hx hy =>
      obtain ⟨r,rfl⟩ := hx
      obtain ⟨s,rfl⟩ := hy
      exact ⟨r+s,add_smul _ _ _⟩
end Ring

variable {X : Scheme.{0}} (L : X.Modules) (a : ℕ)
open PiTensorProduct

abbrev rawSec (V : X.Opens) := PowSec a ↥Γ(X,V) ↥Γ(L,V)

def rawMap {V W : X.Opens} (i : W ⟶ V) : rawSec L a V →+ rawSec L a W :=
  tensorRes a (X.presheaf.map i.op).hom (L.presheaf.map i.op).hom (L.map_smul i)

lemma rawPure {V W : X.Opens} (i : W ⟶ V) (x : Fin a → Γ(L,V)) :
    rawMap L a i (tprod ↥Γ(X,V) x) =
      tprod ↥Γ(X,W) (fun j => L.presheaf.map i.op (x j)) :=
  tensorRes_pure a (X.presheaf.map i.op).hom (L.presheaf.map i.op).hom (L.map_smul i) x

lemma rawScalar {V W : X.Opens} (i : W ⟶ V) (r : Γ(X,V)) (x : rawSec L a V) :
    rawMap L a i (r • x) = X.presheaf.map i.op r • rawMap L a i x :=
  tensorRes_scalar a (X.presheaf.map i.op).hom (L.presheaf.map i.op).hom (L.map_smul i) r x

def raw : TopCat.Presheaf Ab X where
  obj V := AddCommGrpCat.of (rawSec L a V.unop)
  map f := AddCommGrpCat.ofHom (rawMap L a f.unop)
  map_id V := by
    apply ConcreteCategory.hom_ext
    intro x
    change rawMap L a (𝟙 V.unop) x = x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      rw [rawScalar,rawPure]
      simp
    | add x y hx hy => rw [map_add,hx,hy]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change rawMap L a (g.unop ≫ f.unop) x = rawMap L a g.unop (rawMap L a f.unop x)
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      rw [rawScalar,rawPure,rawScalar,rawPure,rawScalar,rawPure]
      simp only [op_comp, Quiver.Hom.op_unop, Functor.map_comp, ConcreteCategory.comp_apply]
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

def rawModule : X.PresheafOfModules := by
  letI : ∀ V, Module (X.ringCatSheaf.obj.obj V) ((raw L a).obj V) :=
    fun V => inferInstanceAs (Module ↥Γ(X,V.unop) (rawSec L a V.unop))
  exact PresheafOfModules.ofPresheaf (R := X.ringCatSheaf.obj) (raw L a)
    (fun _ _ i r x => rawScalar L a i.unop r x)

def tensorPower : X.Modules :=
  (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).obj
    (rawModule L a)

def unitMap : raw L a ⟶ (tensorPower L a).presheaf :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology X) (raw L a)

def unitLinear (V : X.Opens) : rawSec L a V →ₗ[Γ(X,V)] Γ(tensorPower L a,V) where
  toFun := (unitMap L a).app (op V)
  map_add' := by intros; exact map_add _ _ _
  map_smul' r x := by
    exact (((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).unit.app (rawModule L a)).app (op V)).hom.map_smul r x

def power (V : X.Opens) :
    MultilinearMap (RingHom.id ↥Γ(X,V)) (fun _ : Fin a => ↥Γ(L,V)) ↥Γ(tensorPower L a,V) :=
  (unitLinear L a V).compMultilinearMap (tprod ↥Γ(X,V))

theorem power_restrict {V W : X.Opens} (i : W ⟶ V) (x : Fin a → Γ(L,V)) :
    (tensorPower L a).presheaf.map i.op (power L a V x) =
      power L a W (fun j => L.presheaf.map i.op (x j)) := by
  have h := (unitMap L a).naturality i.op
  have h' := ConcreteCategory.congr_hom h (tprod ↥Γ(X,V) x)
  change (unitMap L a).app (op W) (rawMap L a i (tprod ↥Γ(X,V) x)) = _ at h'
  rw [rawPure] at h'
  exact h'.symm

private theorem onTrivialOpen {P : TopCat.Presheaf Ab X} (M : X.Modules)
    (η : P ⟶ M.presheaf)
    [CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) η]
    [CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) η]
    (U : X.Opens) (b : ∀ V : X.Opens, V ≤ U → ↥Γ(X,V) → P.obj (op V))
    (hb : ∀ V h, Function.Bijective (b V h))
    (nat : ∀ (V W : X.Opens) (hv : V ≤ U) (i : W ⟶ V) (r : Γ(X,V)),
      P.map i.op (b V hv r) = b W (i.le.trans hv) (X.presheaf.map i.op r)) :
    Function.Bijective (fun r => η.app (op U) (b U le_rfl r)) := by
  let ψ := fun (V : X.Opens) (h : V ≤ U) (r : Γ(X,V)) => η.app (op V) (b V h r)
  have res (V W : X.Opens) (hv : V ≤ U) (i : W ⟶ V) (r : Γ(X,V)) :
      M.presheaf.map i.op (ψ V hv r) = ψ W (i.le.trans hv) (X.presheaf.map i.op r) := by
    unfold ψ
    rw [← NatTrans.naturality_apply η, nat]
  have inj (V : X.Opens) (hv : V ≤ U) : Function.Injective (ψ V hv) := by
    intro r s h
    have loc (x : V) : ∃ (W : X.Opens) (i : W ⟶ V),
        X.presheaf.map i.op r = X.presheaf.map i.op s ∧ x.val ∈ W := by
      obtain ⟨W,i,hi,hx⟩ := CategoryTheory.Presheaf.equalizerSieve_mem
        (Opens.grothendieckTopology X) η (b V hv r) (b V hv s) h x.val x.property
      change P.map i.op (b V hv r) = P.map i.op (b V hv s) at hi
      rw [nat,nat] at hi
      exact ⟨W,i,(hb _ _).1 hi,hx⟩
    choose W i hi hx using loc
    exact X.sheaf.eq_of_locally_eq' W V i
      (fun x h => Opens.mem_iSup.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩) r s hi
  refine ⟨inj U le_rfl,?_⟩
  intro t
  have loc (x : U) : ∃ (V : X.Opens) (i : V ⟶ U) (r : Γ(X,V)),
      ψ V i.le r = M.presheaf.map i.op t ∧ x.val ∈ V := by
    obtain ⟨V,i,⟨s,hs⟩,hx⟩ := CategoryTheory.Presheaf.imageSieve_mem
      (Opens.grothendieckTopology X) η (U := op U) t x.val x.property
    obtain ⟨r,rfl⟩ := (hb V i.le).2 s
    exact ⟨V,i,r,hs,hx⟩
  choose V i r hr hx using loc
  have cov : U ≤ ⨆ x, V x := fun x h => Opens.mem_iSup.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
  have compat (x y : U) :
      X.presheaf.map (homOfLE (inf_le_left : V x ⊓ V y ≤ V x)).op (r x) =
      X.presheaf.map (homOfLE (inf_le_right : V x ⊓ V y ≤ V y)).op (r y) := by
    apply inj _ (inf_le_left.trans (i x).le)
    rw [← res _ _ (i x).le, ← res _ _ (i y).le, hr, hr,
      ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← M.presheaf.map_comp, ← M.presheaf.map_comp]
    rfl
  obtain ⟨s,hs,_⟩ := X.sheaf.existsUnique_gluing' V U i cov r compat
  refine ⟨s,?_⟩
  let G : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  apply G.eq_of_locally_eq' V U i cov
  intro x
  change M.presheaf.map (i x).op (ψ U le_rfl s) = M.presheaf.map (i x).op t
  have hsx : X.presheaf.map (i x).op s = r x := hs x
  rw [res, hsx]
  exact hr x

private theorem basisTransfer (U : X.Opens) (v : Γ(L,U))
    (basis : ∀ (V : X.Opens) (h : V ≤ U), Function.Bijective
      (fun r : Γ(X,V) => r • (tprod ↥Γ(X,V)
        (fun _ : Fin a => L.presheaf.map (homOfLE h).op v) : rawSec L a V))) :
    Function.Bijective (fun r : Γ(X,U) => r • power L a U (fun _ => v)) := by
  letI : CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      (unitMap L a) := by unfold unitMap; infer_instance
  letI : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      (unitMap L a) := by unfold unitMap; infer_instance
  let b := fun (V : X.Opens) (h : V ≤ U) (r : Γ(X,V)) => r •
    (tprod ↥Γ(X,V) (fun _ : Fin a => L.presheaf.map (homOfLE h).op v) : rawSec L a V)
  have nat (V W : X.Opens) (hv : V ≤ U) (i : W ⟶ V) (r : Γ(X,V)) :
      rawMap L a i (b V hv r) = b W (i.le.trans hv) (X.presheaf.map i.op r) := by
    unfold b
    rw [rawScalar,rawPure]
    have he : L.presheaf.map i.op (L.presheaf.map (homOfLE hv).op v) =
        L.presheaf.map (homOfLE (i.le.trans hv)).op v := by
      rw [← ConcreteCategory.comp_apply, ← L.presheaf.map_comp]
      rfl
    simp only [he]
  have bij := onTrivialOpen (P := raw L a) (tensorPower L a) (unitMap L a) U b basis nat
  have h : (fun r : Γ(X,U) => (unitMap L a).app (op U) (b U le_rfl r)) =
      (fun r : Γ(X,U) => r • power L a U (fun _ => v)) := by
    funext r
    change unitLinear L a U (r • tprod ↥Γ(X,U)
      (fun _ : Fin a => L.presheaf.map (𝟙 (op U)) v)) = _
    rw [map_smul,L.presheaf.map_id,ConcreteCategory.id_apply]
    rfl
  rw [← h]
  exact bij

theorem power_basis (U : X.Opens) (v : Γ(L,U))
    (basis : ∀ (V : X.Opens) (h : V ≤ U),
      Function.Bijective (fun r : Γ(X,V) => r • L.presheaf.map (homOfLE h).op v)) :
    Function.Bijective (fun r : Γ(X,U) => r • power L a U (fun _ => v)) :=
  basisTransfer L a U v fun V h => tensorBasis a _ (basis V h)

theorem power_zero (U : X.Opens) :
    Function.Bijective (fun r : Γ(X,U) => r • power L 0 U (fun _ => 0)) := by
  apply basisTransfer L 0 U 0
  intro V h
  let d : rawSec L 0 V ≃ₗ[Γ(X,V)] ↥Γ(X,V) := PiTensorProduct.isEmptyEquiv (Fin 0)
  have he : (fun r : Γ(X,V) => r • (tprod ↥Γ(X,V)
      (fun _ : Fin 0 => L.presheaf.map (homOfLE h).op 0) : rawSec L 0 V)) = d.symm := by
    funext r
    apply d.injective
    rw [map_smul, d.apply_symm_apply]
    simp [d]
  rw [he]
  exact d.symm.bijective

#print axioms power_restrict
#print axioms power_basis
#print axioms power_zero
end
end Q484.Projection.N6Power
