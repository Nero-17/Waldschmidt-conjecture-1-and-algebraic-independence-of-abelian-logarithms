import Q484.HeightFull.MarkedUnitGraph
import Q484.HeightFull.MarkedUnitAtlas

namespace Q484.Height.MarkedUnit
open MvPolynomial

/-- Choose the two representatives on each triple of charts before passing to
any extension or selecting charts at points of the group. -/
theorem law_representatives {K I J : Type} [Field K]
    (R : J × J × J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
    (q : ∀ j, MvPolynomial (Fin 3 × I) K →ₐ[K] R j)
    (closed : ∀ j, Function.Surjective (q j)) (s : ∀ j, (R j)ˣ) :
    ∃ P : (J × J × J) × Bool → MvPolynomial (Fin 3 × I) K,
      ∀ (L : Type) [Field L] [Algebra K L] {G : Type} [AddCommGroup G]
        (chart : G → J) (z : G → I → L) (u : J → J → J → G → G → Lˣ),
      (∀ y w, let j := (chart y, chart w, chart (y+w))
        ∃ ev : R j →ₐ[K] L,
          (∀ i : Fin 3 × I, ev (q j (X i)) = z (![y,w,y+w] i.1) i.2) ∧
          ↑(u (chart y) (chart w) (chart (y+w)) y w) = ev ↑(s j)) →
      ∀ y w, let e := u (chart y) (chart w) (chart (y+w)) y w
        ∀ r : L, r = ↑e ∨ r = ↑e⁻¹ → ∃ d,
          r = aeval (fun i : Fin 3 × I => z (![y,w,y+w] i.1) i.2) (P d) := by
  obtain ⟨P,hP⟩ := closed_representatives R q closed s
  refine ⟨P,?_⟩
  intro L _ _ G _ chart z u pts y w
  obtain ⟨ev,hz,hu⟩ := pts y w
  let j := (chart y, chart w, chart (y+w))
  have he : u (chart y) (chart w) (chart (y+w)) y w =
      Units.map ev.toMonoidHom (s j) := Units.ext hu
  dsimp only
  rw [he]
  exact hP L j ev _ hz

#print axioms law_representatives
end Q484.Height.MarkedUnit
