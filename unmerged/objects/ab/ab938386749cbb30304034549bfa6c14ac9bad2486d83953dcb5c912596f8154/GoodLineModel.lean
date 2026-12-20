import Q484.HeightFull.GoodLineChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {T : Scheme.{0}} {I J : Type} [Finite I] [Finite J]

theorem goodLineFan {L : I → Over T} {P : Over T}
    (pr : ∀ i, P ⟶ L i) (fan : IsLimit (Fan.mk (f := L) P pr))
    (h : ∀ i, IsSeparated (L i).hom ∧ LocallyOfFiniteType (L i).hom) :
    IsSeparated P.hom ∧ LocallyOfFiniteType P.hom := by
  constructor
  · exact goodLineFanProperty (@IsSeparated.{0}) (fun _ => by intros; infer_instance) pr fan (fun i => (h i).1)
  · exact goodLineFanProperty (@LocallyOfFiniteType.{0}) (fun _ => by intros; infer_instance) pr fan
      (fun i => (h i).2)

theorem goodLineModel {X Y Z : Over T} [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    (π : X ⟶ Z) (pr : I → (Z ⟶ Y)) (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (E L : J → Over Z.left) (zero : ∀ j, Z.left ⟶ (E j).left)
    (hz : ∀ j, zero j ≫ (E j).hom = 𝟙 Z.left)
    (i : ∀ j, L j ⟶ E j) [∀ j, IsOpenImmersion (i j).left]
    (complement : ∀ j, Set.range (i j).left = (Set.range (zero j))ᶜ)
    (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
    (charts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ GoodLineChart (E j) (zero j) U) :
    IsSeparated X.hom ∧ LocallyOfFiniteType X.hom ∧
    (∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ LineChart (E j) (zero j) U) ∧
    (∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ X.left, s ≫ π.left = U.ι) := by
  obtain ⟨hZ, hZ'⟩ := goodLineFan (L := fun _ : I => Y) pr fan
    (fun _ => ⟨inferInstance, inferInstance⟩)
  have hL : ∀ j, IsSeparated (L j).hom ∧ LocallyOfFiniteType (L j).hom := by
    intro j
    obtain ⟨he, he'⟩ := goodLineProperties (charts j)
    rw [← Over.w (i j)]
    exact ⟨inferInstance, inferInstance⟩
  have hπ : IsSeparated π.left ∧ LocallyOfFiniteType π.left := goodLineFan lp lf hL
  obtain ⟨hs, ht⟩ := hπ
  have hc : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ LineChart (E j) (zero j) U := by
    intro j y
    obtain ⟨U, hy, h⟩ := charts j y
    exact ⟨U, hy, h.chart⟩
  refine ⟨?_, ?_, hc, line_complement_product_sections π E L zero hz i complement lp lf hc⟩
  · rw [← Over.w π]
    infer_instance
  · rw [← Over.w π]
    infer_instance

end Q484.Height


