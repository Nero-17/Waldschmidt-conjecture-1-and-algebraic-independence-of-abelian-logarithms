import Q484.HeightFull.MarkedUnitSelected
import Q484.HeightFull.MarkedUnitArch

namespace Q484.Height.MarkedUnit
open NumberField Filter MvPolynomial Real
variable {K I D J T L F : Type} [Field K] [Fintype D]
  [NormedField L] [Algebra K L] [Field F]
  (C : MvPolynomial Unit K) (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (q : ∀ j, MvPolynomial (I ⊕ D ⊕ D) K →ₐ[K] R j)
  (s : ∀ j, (R j)ˣ) (P : T → MvPolynomial (Fin 3 × I) K) (b : J → Kˣ)

def AtlasGraph (H : ℝ) (σ : F →+* L) (w : F) : Prop :=
  ∀ A, SelectedBound P b L A → LocalGraph C R q s A H σ w

theorem atlasGraph_of_division {G : Type} [AddCommGroup G]
    (chart : G → J) (z : G → I → L) (hz : ∀ y i, ‖z y i‖ ≤ 1)
    (t : J → G → Lˣ) (u : J → J → J → G → G → Lˣ) (Y₀ : G)
    (base : ↑(t (chart Y₀) Y₀) = algebraMap K L (b (chart Y₀)))
    (law : ∀ y w, t (chart (y+w)) (y+w) =
      t (chart y) y * t (chart w) w * u (chart y) (chart w) (chart (y+w)) y w)
    (rep : ∀ y w, let e := u (chart y) (chart w) (chart (y+w)) y w
      ∀ r : L, r = ↑e ∨ r = ↑e⁻¹ → ∃ d,
        r = aeval (fun i : Fin 3 × I => z (![y,w,y+w] i.1) i.2) (P d))
    (Y : G) (N a : ℕ) (hn : 0 < N) (ha : a ≤ N) (eq : N • Y = a • Y₀)
    (x y : D → L) (H : ℝ) (l : D → ℝ) (hx : ∀ i, log (max 1 ‖x i‖) / 2 ≤ l i)
    (hH : ∑ i, l i ≤ H) (curve : ∀ i, y i ^ 2 = aeval (fun _ => x i) C)
    (pt : R (chart Y) →ₐ[K] L)
    (ev : ∀ i, pt (q (chart Y) (X i)) = Sum.elim (z Y) (Sum.elim x y) i)
    (σ : F →+* L) (w : F) (hw : σ w = ↑(t (chart Y) Y) * pt ↑(s (chart Y))) :
    AtlasGraph C R q s P b H σ w := by
  intro A hA
  let e := Units.map pt.toMonoidHom (s (chart Y))
  exact ⟨t (chart Y) Y * e,chart Y,z Y,x,y,pt,t (chart Y) Y,hw.symm,hz Y,
    (Finset.sum_le_sum (fun i _ => hx i)).trans hH,curve,ev,rfl,
    hA chart z hz t u Y₀ base law rep Y N a hn ha eq⟩

#print axioms atlasGraph_of_division
end Q484.Height.MarkedUnit
