import Q484.Crystal.ExceptionNeroOriginOpen

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
namespace Q484.Crystal.NeroFirstCopy
variable {L : Type} [Field L]
  {A B D : Over (Spec (CommRingCat.of L))} [GrpObj A] [GrpObj B]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7OpenTransport23 (j : D ⟶ A) (e : A ≅ B)
    (origin : (1 : T ⟶ A) ≫ e.hom = (1 : T ⟶ B))
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ) :
    Set.range (j ≫ e.hom).left = {(1 : T ⟶ B).left (IsLocalRing.closedPoint L)}ᶜ := by
  let o := IsLocalRing.closedPoint L
  have ho : e.hom.left ((1 : T ⟶ A).left o) = (1 : T ⟶ B).left o :=
    congrArg (fun g : T ⟶ B => g.left o) origin
  have hi (a : A.left) : e.inv.left (e.hom.left a) = a :=
    congrArg (fun g : A ⟶ A => g.left a) e.hom_inv_id
  have hr (b : B.left) : e.hom.left (e.inv.left b) = b :=
    congrArg (fun g : B ⟶ B => g.left b) e.inv_hom_id
  ext b
  change (∃ a : D.left, e.hom.left (j.left a) = b) ↔ b ≠ (1 : T ⟶ B).left o
  constructor
  · rintro ⟨a,rfl⟩ h
    have ha : j.left a ∈ Set.range j.left := ⟨a,rfl⟩
    rw [image] at ha
    exact ha ((hi _).symm.trans ((congrArg (fun x : B.left => e.inv.left x)
      (h.trans ho.symm)).trans (hi _)))
  · intro h
    have ha : e.inv.left b ∈ Set.range j.left := by
      rw [image]
      change e.inv.left b ≠ (1 : T ⟶ A).left o
      intro he
      exact h ((hr b).symm.trans ((congrArg (fun x : A.left => e.hom.left x) he).trans ho))
    obtain ⟨a,ha⟩ := ha
    exact ⟨a, (congrArg (fun x : A.left => e.hom.left x) ha).trans (hr b)⟩

#print axioms specialN7OpenTransport23
end Q484.Crystal.NeroFirstCopy
