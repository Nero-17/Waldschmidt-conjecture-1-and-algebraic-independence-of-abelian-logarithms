import Q484.Unnumbered.TranslateGlueN6

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
namespace Q484.Unnumbered
noncomputable section
universe u
variable {K : Type u} [Field K] [IsAlgClosed K]

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
theorem translateConstantGlueN6
    (A Y : Over (Spec (.of K))) [GrpObj A] [GrpObj Y]
    [LocallyOfFiniteType A.hom] [IsReduced A.left]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    (U : A.left.Opens) (hne : (U : Set A.left).Nonempty)
    (r : (𝟙_ (Over (Spec (.of K))) ⟶ A) →* (𝟙_ (Over (Spec (.of K))) ⟶ Y))
    (c : 𝟙_ (Over (Spec (.of K))) ⟶ Y)
    (g : Over.mk (U.ι ≫ A.hom) ⟶ Y)
    (values : ∀ p : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (U.ι ≫ A.hom),
      p ≫ g = r (p ≫ Over.homMk U.ι rfl) * c) :
    ∃ F : A ⟶ Y, ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ A, x ≫ F = r x := by
  let D := Over.mk (U.ι ≫ A.hom)
  let j : D ⟶ A := Over.homMk U.ι rfl
  let T := 𝟙_ (Over (Spec (.of K)))
  let h (a : T ⟶ A) : D ⟶ A := j ≫ (leftShiftN6 a).hom
  let k (a : T ⟶ A) : D ⟶ Y := ((toUnit D ≫ r a) * g) * (toUnit D ≫ c⁻¹)
  have value (a : T ⟶ A) (p : T ⟶ D) : p ≫ k a = r (p ≫ h a) := by
    have e : p ≫ g = r (p ≫ j) * c := values p
    have t : p ≫ toUnit D = 𝟙 T := by simp [T]
    dsimp only [k, h]
    rw [comp_mul, comp_mul, ← Category.assoc, t, Category.id_comp, e,
      ← Category.assoc p (toUnit D), t, Category.id_comp,
      ← Category.assoc p j, leftShiftN6_apply, map_mul]
    exact (congrArg (fun z => z * c⁻¹) (mul_assoc (r a) (r (p ≫ j)) c).symm).trans (mul_inv_cancel_right _ _)
  let V : A.left.OpenCover.{u} :=
    { I₀ := T ⟶ A
      X := fun _ => D.left
      f := fun a => (h a).left
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        constructor
        · intro x
          have hx := (schemeTranslateCoverN6 A U.isOpen hne).symm ▸
            (show x ∈ (Set.univ : Set A.left) from Set.mem_univ x)
          obtain ⟨a, y, hy, eq⟩ := Set.mem_iUnion.mp hx
          exact ⟨a, ⟨y, hy⟩, eq⟩
        · intro a
          change IsOpenImmersion (U.ι ≫ (leftShiftN6 a).hom.left)
          letI : IsIso (leftShiftN6 a).hom.left :=
            inferInstanceAs (IsIso ((Over.forget _).map (leftShiftN6 a).hom))
          infer_instance }
  have compat (a b : T ⟶ A) (p q : Spec (.of K) ⟶ D.left)
      (hp : p ≫ (h a).left ≫ A.hom = 𝟙 _) (eq : p ≫ (h a).left = q ≫ (h b).left) :
      p ≫ (k a).left = q ≫ (k b).left := by
    have hq : q ≫ (h b).left ≫ A.hom = 𝟙 _ := by
      rw [← Category.assoc, ← eq, Category.assoc, hp]
    let P : T ⟶ D := Over.homMk p (by rwa [Over.w] at hp)
    let Q : T ⟶ D := Over.homMk q (by rwa [Over.w] at hq)
    have same : P ≫ h a = Q ≫ h b := by ext1; exact eq
    have e := (value a P).trans ((congrArg r same).trans (value b Q).symm)
    exact congrArg (fun z : T ⟶ Y => z.left) e
  obtain ⟨F, ⟨base, fac⟩, _⟩ := glueAtRationalPointsN6 A.hom Y.hom V
    (fun a => (k a).left) (fun a => (Over.w (k a)).trans (Over.w (h a)).symm) compat
  let L : A ⟶ Y := Over.homMk F base
  refine ⟨L, fun x => ?_⟩
  obtain ⟨a, ha⟩ := V.exists_eq (x.left (IsLocalRing.closedPoint K))
  have incl : Set.range x.left ⊆ Set.range (V.f a) := by
    rintro _ ⟨z, rfl⟩
    have ez : z = IsLocalRing.closedPoint K := Subsingleton.elim (α := ↥(Spec (.of K))) _ _
    rwa [ez]
  letI : IsOpenImmersion (V.f a) := V.map_prop a
  let p := IsOpenImmersion.lift (V.f a) x.left incl
  have ep : p ≫ (h a).left = x.left := IsOpenImmersion.lift_fac _ _ incl
  let P : T ⟶ D := Over.homMk p (by
    rw [← Over.w (h a), ← Category.assoc, ep, Over.w])
  have e : P ≫ h a = x := by ext1; exact ep
  have w : h a ≫ L = k a := by ext1; exact fac a
  rw [← e, Category.assoc, w, value]

#print axioms translateConstantGlueN6
end
end Q484.Unnumbered

