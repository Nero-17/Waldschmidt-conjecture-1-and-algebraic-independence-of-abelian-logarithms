import JYHeightTranspose
import JTHeightCover

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Height.SegreChart

namespace Q484.AddChange
noncomputable section

variable {K : Type} [Field K] {n : ℕ} {X Y : Scheme.{0}}
    (e : X ⟶ space (Fin n) K) (inv : X ⟶ X) (s : X ⟶ Y) (t : Y ⟶ Y)
    (u : ∀ p : Fin n × Fin n, (jointPivotOpen e (inv ≫ e) p).toScheme ⟶
      Spec (CommRingCat.of (MvPolynomial
        ({i : Fin n // i ≠ p.1} ⊕ {j : Fin n // j ≠ p.2}) K)))
    (v : ∀ a b : Fin n, Spec (CommRingCat.of
      (MvPolynomial {ij : Fin n × Fin n // ij ≠ (a,b)} K)) ⟶ Y)
    (hs : ∀ p, (jointPivotOpen e (inv ≫ e) p).ι ≫ s =
      u p ≫ Spec.map (CommRingCat.ofHom (chartMap K p.1 p.2).toRingHom) ≫ v p.1 p.2)
    (hi : ∀ p, ((jointPivotOpen e (inv ≫ e) p).ι ≫ inv) ≫ s =
      u p ≫ (Spec.map (CommRingCat.ofHom (transposeTarget K p.2 p.1).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (chartMap K p.2 p.1).toRingHom)) ≫ v p.2 p.1)
    (ht : ∀ a b, v a b ≫ t =
      Spec.map (CommRingCat.ofHom (transposeSource K b a).toRingHom) ≫ v b a)

include hs hi ht in
theorem jointPivotTranspose : inv ≫ s = s ≫ t := by
  apply jointPivotChange e inv s t
  intro p
  rw [hi p, hs p, chartMap_transpose_spec K p.2 p.1]
  simp only [Category.assoc, ht]

theorem transposeSpecTwice (a b : Fin n) :
    Spec.map (CommRingCat.ofHom (transposeSource K b a).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (transposeSource K a b).toRingHom) = 𝟙 _ := by
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (transposeSource K a b).toRingHom ≫
      CommRingCat.ofHom (transposeSource K b a).toRingHom =
      𝟙 (CommRingCat.of (MvPolynomial {ij : Fin n × Fin n // ij ≠ (a,b)} K)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    exact DFunLike.congr_fun (transposeSource_twice K a b) p
  rw [h, Spec.map_id]

include hs hi ht in
theorem jointPivotInversionTwice : (inv ≫ inv) ≫ s = s := by
  have h := jointPivotTranspose e inv s t u v hs hi ht
  rw [Category.assoc, h, ← Category.assoc, h]
  apply jointPivotHomExt e (inv ≫ e)
  intro p
  have hv : v p.1 p.2 ≫ t ≫ t = v p.1 p.2 := by
    rw [← Category.assoc, ht, Category.assoc, ht, ← Category.assoc,
      transposeSpecTwice, Category.id_comp]
  rw [Category.assoc s t t, ← Category.assoc, hs p,
    Category.assoc, Category.assoc, hv]

include hs hi ht in
theorem jointPivotInvolution [Mono s] : inv ≫ inv = 𝟙 X := by
  apply (cancel_mono s).mp
  rw [Category.id_comp]
  exact jointPivotInversionTwice e inv s t u v hs hi ht

#print axioms jointPivotInvolution
end
end Q484.AddChange
