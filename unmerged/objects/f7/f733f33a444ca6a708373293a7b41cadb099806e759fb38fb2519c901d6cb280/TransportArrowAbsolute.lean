import Mathlib
namespace Q484.Crystal
open CategoryTheory AlgebraicGeometry
universe u
noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

def transportArrowPower (n : ℕ) (R : Type u) [CommRing R] (hp : (p:R) = 0) : R →+* R where
  toFun x := x ^ (p^n)
  map_one' := one_pow _
  map_zero' := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  map_mul' x y := mul_pow _ _ _
  map_add' x y := by
    nontriviality R
    letI : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp
    exact add_pow_expChar_pow _ _ _ _

def transportArrowPresheaf (n : ℕ) (X : Scheme.{u}) (hp : ∀ U : X.Opens, (p : Γ(X,U)) = 0) :
    X.toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := 𝟙 _
  c := {
    app := fun U => CommRingCat.ofHom (transportArrowPower n _ (hp U.unop))
    naturality := by
      intro U V f
      ext x
      exact (map_pow (X.presheaf.map f).hom x (p^n)).symm }

def transportArrowAbsolute (n : ℕ) (X : Scheme.{u}) (hp : ∀ U : X.Opens, (p : Γ(X,U)) = 0) :
    X ⟶ X := by
  refine ⟨⟨transportArrowPresheaf n X hp, ?_⟩⟩
  intro x
  constructor
  intro t ht
  obtain ⟨U,hx,s,rfl⟩ := X.presheaf.exists_germ_eq t
  have h := congrArg (fun f => CommRingCat.Hom.hom f s)
    (PresheafedSpace.stalkMap_germ (transportArrowPresheaf n X hp) U x hx)
  change (transportArrowPresheaf n X hp).stalkMap x ((X.presheaf.germ U x hx) s) =
    (X.presheaf.germ U x hx).hom (s ^ (p^n)) at h
  rw [map_pow] at h
  exact (isUnit_pow_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp (h ▸ ht)

def transportArrowAbsoluteNat (n : ℕ) (S : Scheme.{u}) (hp : (p : Γ(S,⊤)) = 0) :
    Over.forget S ⟶ Over.forget S where
  app X := transportArrowAbsolute (p:=p) n X.left (fun U => by
    rw [← map_natCast (X.hom.appLE ⊤ U (by simp)).hom, hp, map_zero])
  naturality X Y f := by
    apply Scheme.Hom.ext (by rfl)
    intro U
    rw [eqToHom_refl, op_id]
    erw [X.left.presheaf.map_id, Category.comp_id]
    ext s
    exact map_pow (f.left.app U).hom s (p^n)

#print axioms transportArrowAbsoluteNat
end
end Q484.Crystal


