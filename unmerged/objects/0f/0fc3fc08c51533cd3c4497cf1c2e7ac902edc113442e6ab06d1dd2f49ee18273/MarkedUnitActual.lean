import Q484.HeightFull.MarkedUnitLaw
import Q484.HeightFull.MarkedUnitNormalize
import Q484.HeightFull.MarkedUnitSection

namespace Q484.Height.MarkedUnit
open MvPolynomial Real
set_option maxHeartbeats 1000000
variable {K I D : Type} [Field K] [Finite I] [Fintype D]
  (R : I → Type) [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
  (q : ∀ i, MvPolynomial (I ⊕ D ⊕ D) K →ₐ[K] R i)
  (s : ∀ i, (R i)ˣ)
  (T : I × I × I → Type) [∀ i, CommRing (T i)] [∀ i, Algebra K (T i)]
  (p : ∀ i, MvPolynomial (Fin 3 × I) K →ₐ[K] T i)
  (u : ∀ i, (T i)ˣ)

def RepresentsLaw (P : ((I × I × I) × Bool) → MvPolynomial (Fin 3 × I) K) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] {G : Type} [AddCommGroup G]
    (chart : G → I) (z : G → I → L) (e : I → I → I → G → G → Lˣ),
    (∀ y w, let j := (chart y, chart w, chart (y+w))
      ∃ ev : T j →ₐ[K] L,
        (∀ i : Fin 3 × I, ev (p j (X i)) = z (![y,w,y+w] i.1) i.2) ∧
        ↑(e (chart y) (chart w) (chart (y+w)) y w) = ev ↑(u j)) →
    ∀ y w, let a := e (chart y) (chart w) (chart (y+w)) y w
      ∀ r : L, r = ↑a ∨ r = ↑a⁻¹ → ∃ d,
        r = aeval (fun i : Fin 3 × I => z (![y,w,y+w] i.1) i.2) (P d)

theorem representsLaw_exists (closed : ∀ i, Function.Surjective (p i)) :
    ∃ P, RepresentsLaw T p u P := law_representatives T p closed u

variable {F L G B : Type} [Field F] [Algebra K F] [NormedField L] [Algebra K L]
    [AddCommGroup G] [AddCommGroup B]
    (proj : G →+ B) (κ : proj.ker ≃+ Additive Fˣ)
    (S : I → B → G) (hS : ∀ j x, proj (S j x) = x)
    (W : B → G) (hW : ∀ x, proj (W x) = x)

theorem atlasGraph_of_section (C : MvPolynomial Unit K)
    (P : ((I × I × I) × Bool) → MvPolynomial (Fin 3 × I) K)
    (hP : RepresentsLaw T p u P) (b : I → Kˣ)
    (v : G → I → F) (hv : ∀ y, ∃ i, v y i ≠ 0)
    (Y₀ Y : G) (N a : ℕ) (hn : 0 < N) (ha : a ≤ N) (eq : N • Y = a • Y₀)
    (base : ∀ i, v Y₀ i ≠ 0 → ↑(sectionUnit proj κ S hS i Y₀) = algebraMap K F (b i))
    (addition : ∀ y w (j : I × I × I), v y j.1 ≠ 0 → v w j.2.1 ≠ 0 →
      v (y+w) j.2.2 ≠ 0 → ∃ ev : T j →ₐ[K] F,
      (∀ i : Fin 3 × I, ev (p j (X i)) = v (![y,w,y+w] i.1) i.2 /
        v (![y,w,y+w] i.1) (![j.1,j.2.1,j.2.2] i.1)) ∧
      ↑(sectionError proj κ S hS j.1 j.2.1 j.2.2 (proj y) (proj w)) = ev ↑(u j))
    (x y : D → F) (curve : ∀ i, y i ^ 2 = aeval (fun _ => x i) C)
    (change : ∀ j, v Y j ≠ 0 → ∃ pt : R j →ₐ[K] F,
      (∀ i, pt (q j (X i)) = Sum.elim (fun k => v Y k / v Y j) (Sum.elim x y) i) ∧
      ↑(sectionChange proj κ S hS W hW j (proj Y)) = pt ↑(s j))
    (σ : F →ₐ[K] L) (H : ℝ) (l : D → ℝ)
    (hx : ∀ i, log (max 1 ‖σ (x i)‖) / 2 ≤ l i) (hH : ∑ i, l i ≤ H) :
    AtlasGraph C R q s P b H σ.toRingHom (markedCoordinate proj κ W hW Y) := by
  obtain ⟨c,hc,hz⟩ := exists_normalized_chart v hv σ.toRingHom
  obtain ⟨pt,hev,hs⟩ := change (c Y) (hc Y)
  let z := fun y i => σ (v y i / v y (c y))
  let t := fun i y => Units.map σ.toMonoidHom (sectionUnit proj κ S hS i y)
  let e := fun i j k y w => Units.map σ.toMonoidHom
    (sectionError proj κ S hS i j k (proj y) (proj w))
  refine atlasGraph_of_division C R q s P b c z hz t e Y₀ ?_ ?_
    (hP L c z e ?_) Y N a hn ha eq (σ ∘ x) (σ ∘ y) H l hx hH ?_
    (σ.comp pt) ?_ σ.toRingHom _ ?_
  · change σ ↑(sectionUnit proj κ S hS (c Y₀) Y₀) = _
    rw [base _ (hc _),σ.commutes]
  · intro y w
    unfold t e
    rw [sectionLaw,map_mul,map_mul]
  · intro y w
    obtain ⟨ev,he,hu⟩ := addition y w (c y,c w,c (y+w)) (hc y) (hc w) (hc _)
    refine ⟨σ.comp ev,?_,congrArg σ hu⟩
    rintro ⟨i,k⟩
    rw [AlgHom.comp_apply,he]
    fin_cases i <;> rfl
  · intro i
    simpa only [Function.comp_apply,map_pow,MvPolynomial.comp_aeval_apply,Function.comp_def]
      using congrArg σ (curve i)
  · intro i
    rw [AlgHom.comp_apply,hev]
    rcases i with i | (i | i) <;> rfl
  · change σ ↑(markedCoordinate proj κ W hW Y) =
      σ ↑(sectionUnit proj κ S hS (c Y) Y) * σ (pt ↑(s (c Y)))
    rw [sectionSwitch proj κ S hS W hW (c Y),Units.val_mul,map_mul,hs]

#print axioms atlasGraph_of_section
end Q484.Height.MarkedUnit

