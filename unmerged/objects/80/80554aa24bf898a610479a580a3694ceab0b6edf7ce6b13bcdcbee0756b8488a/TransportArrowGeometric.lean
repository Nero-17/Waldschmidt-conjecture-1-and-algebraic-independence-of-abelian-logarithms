import Q484.CrystalFull.TransportArrowFinite
import Q484.CrystalFull.TransportArrowFunctor
namespace Q484.Crystal
open CategoryTheory AlgebraicGeometry
universe u
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {R T k₀ : Type u} [CommRing R] [CommRing T] [CommRing k₀]
variable {p : ℕ} [Fact p.Prime]
set_option quotPrecheck false
local notation "C" => Over (Spec (.of T))
local notation "S" => Over (Spec (.of k₀))

theorem transportArrowGeometric {A B D E X Y : Matrix (Fin 2) (Fin 2) R}
    (n : ℕ) (hp : (p:T) = 0) (ρ : T →+* k₀) (σ : k₀ →+* T)
    (fac : ∀ x, σ (ρ x) = x ^ (p^n)) :
    let red := Over.pullback (Spec.map (CommRingCat.ofHom ρ))
    let base := Over.pullback (Spec.map (CommRingCat.ofHom σ))
    let fr := transportArrowScheme n hp ρ σ fac
    ∀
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
    (hx : arrowCrysMatrix F α δ f = X) (hy : arrowCrysMatrix F β ε g = Y),
    TransportArrowCrys A B D E X Y := by
  intro red base fr F a b d e w z i j k l f g h hf hg α β δ ε μ ν ha hb hd he hx hy
  exact TransportArrowCrys.mk red base fr F i j k l f g h hf hg α β δ ε μ ν ha hb hd he hx hy
#print axioms transportArrowGeometric
end Q484.Crystal


