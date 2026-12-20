import Q484.Crystal.TraceTransportRowMatrix
namespace Q484.Crystal
open CategoryTheory
universe u v w
variable {R : Type u} [CommRing R] {C : Type v} [Category.{w} C]
set_option maxHeartbeats 1500000

noncomputable def arrowCrysMatrix (F : Cᵒᵖ ⥤ ModuleCat.{u} R)
    {X Y : C} (x : (R × R) ≃ₗ[R] F.obj (.op X)) (y : (R × R) ≃ₗ[R] F.obj (.op Y))
    (f : X ⟶ Y) :=
  traceTransportRowMatrix (x.symm.toLinearMap.comp ((F.map f.op).hom.comp y.toLinearMap))

theorem arrowCrysMatrix_comp (F : Cᵒᵖ ⥤ ModuleCat.{u} R)
    {X Y Z : C} (x : (R × R) ≃ₗ[R] F.obj (.op X)) (y : (R × R) ≃ₗ[R] F.obj (.op Y))
    (z : (R × R) ≃ₗ[R] F.obj (.op Z)) (f : X ⟶ Y) (g : Y ⟶ Z) :
    arrowCrysMatrix F x z (f ≫ g) = arrowCrysMatrix F y z g * arrowCrysMatrix F x y f := by
  unfold arrowCrysMatrix
  rw [← traceTransportRowMatrix_comp, op_comp, F.map_comp]
  apply congrArg traceTransportRowMatrix
  ext t <;> simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    ModuleCat.hom_comp]

/-- The two arrows have the same reduction. The twist factors through reduction. -/
inductive TransportArrowCrys (A B D E X Y : Matrix (Fin 2) (Fin 2) R) : Prop where
  | mk {C S : Type u} [Category.{u} C] [Category.{u} S]
    (red : C ⥤ S) (base : S ⥤ C) (fr : 𝟭 C ⟶ red ⋙ base)
    (F : Cᵒᵖ ⥤ ModuleCat.{u} R)
    {a b d e : C} {w z : S}
    (i : red.obj a ≅ w) (j : red.obj b ≅ w) (k : red.obj d ≅ z) (l : red.obj e ≅ z)
    (f : a ⟶ d) (g : b ⟶ e) (h : w ⟶ z)
    (hf : red.map f ≫ k.hom = i.hom ≫ h) (hg : red.map g ≫ l.hom = j.hom ≫ h)
    (α : (R × R) ≃ₗ[R] F.obj (.op a)) (β : (R × R) ≃ₗ[R] F.obj (.op b))
    (δ : (R × R) ≃ₗ[R] F.obj (.op d)) (ε : (R × R) ≃ₗ[R] F.obj (.op e))
    (μ : (R × R) ≃ₗ[R] F.obj (.op (base.obj w))) (ν : (R × R) ≃ₗ[R] F.obj (.op (base.obj z)))
    (ha : arrowCrysMatrix F α μ (fr.app a ≫ base.map i.hom) = A)
    (hb : arrowCrysMatrix F β μ (fr.app b ≫ base.map j.hom) = B)
    (hd : arrowCrysMatrix F δ ν (fr.app d ≫ base.map k.hom) = D)
    (he : arrowCrysMatrix F ε ν (fr.app e ≫ base.map l.hom) = E)
    (hx : arrowCrysMatrix F α δ f = X) (hy : arrowCrysMatrix F β ε g = Y) :
    TransportArrowCrys A B D E X Y

theorem TransportArrowCrys.square {A B D E X Y : Matrix (Fin 2) (Fin 2) R}
    (sq : TransportArrowCrys A B D E X Y) :
    ∃ U : Matrix (Fin 2) (Fin 2) R, D * X = U * A ∧ E * Y = U * B := by
  cases sq with
  | mk red base fr F i j k l f g h hf hg α β δ ε μ ν ha hb hd he hx hy =>
    refine ⟨arrowCrysMatrix F μ ν (base.map h), ?_, ?_⟩
    · rw [← hd,← hx,← ha,← arrowCrysMatrix_comp,← arrowCrysMatrix_comp]
      apply congrArg (arrowCrysMatrix F α ν)
      rw [← Category.assoc, ← Functor.id_map f, fr.naturality, Functor.comp_map,
        Functor.id_map, Category.assoc, Category.assoc, ← base.map_comp, ← base.map_comp, hf]
    · rw [← he,← hy,← hb,← arrowCrysMatrix_comp,← arrowCrysMatrix_comp]
      apply congrArg (arrowCrysMatrix F β ν)
      rw [← Category.assoc, ← Functor.id_map g, fr.naturality, Functor.comp_map,
        Functor.id_map, Category.assoc, Category.assoc, ← base.map_comp, ← base.map_comp, hg]

#print axioms TransportArrowCrys.square
end Q484.Crystal
