import Q484.Local.FullBall
import Q484.Local.BallPlaces
import Q484.Local.CoefficientHeight
namespace Q484.JointCrystal
open NumberField Q484.Local
open scoped Classical ComplexConjugate
noncomputable section
variable {K F : Type} [Field K] [Field F] [NumberField F] [Algebra K F]
    (τ : F →+* ℂ) (i : K) (hi : τ (algebraMap K F i) = Complex.I)
local notation "Γ" => F ≃ₐ[K] F
def centerConjMap (g : Γ) := τ.comp g.toRingEquiv.toRingHom

include hi in
theorem centerConjTarget (a : (Γ) → ℂ) {A : ℝ} (ha : ∀ g, ‖a g‖ ≤ A) :
    ∃ c : InfinitePlace F → ℂ, (∀ w, w.IsReal → (c w).im = 0) ∧
      (∀ w, ‖c w‖ ≤ A) ∧ ∀ (x : F) (g : Γ),
      ‖(centerConjMap τ g) x - a g‖ =
        ‖(InfinitePlace.mk (centerConjMap τ g)).embedding x - c (InfinitePlace.mk (centerConjMap τ g))‖ := by
  let v := fun g : Γ => InfinitePlace.mk (centerConjMap τ g)
  have im (g : Γ) : centerConjMap τ g (algebraMap K F i) = Complex.I :=
    (congrArg τ (g.commutes i)).trans hi
  have ne (g h : Γ) : ComplexEmbedding.conjugate (centerConjMap τ g) ≠ centerConjMap τ h := by
    intro e
    have t := DFunLike.congr_fun e (algebraMap K F i)
    change conj (centerConjMap τ g (algebraMap K F i)) = centerConjMap τ h (algebraMap K F i) at t
    rw [im,im] at t
    have hfalse := congrArg Complex.im t
    norm_num at hfalse
  have inj : Function.Injective v := by
    intro g h e
    rcases InfinitePlace.mk_eq_iff.mp e with eq | eq
    · exact AlgEquiv.ext fun x => τ.injective (DFunLike.congr_fun eq x)
    · exact (ne g h eq).elim
  let z (g : Γ) := if (v g).embedding = centerConjMap τ g then a g else conj (a g)
  let c := Function.extend v z (fun _ => (0:ℂ))
  have e (g : Γ) : c (v g) = z g := inj.extend_apply z _ g
  refine ⟨c,?_,?_,?_⟩
  · intro w hw
    by_cases h : ∃ g, v g = w
    · obtain ⟨g,rfl⟩ := h
      have hc := InfinitePlace.conjugate_embedding_eq_of_isReal hw
      rcases InfinitePlace.embedding_mk_eq (centerConjMap τ g) with he | he
      · change (v g).embedding = _ at he
        rw [he] at hc
        exact (ne g g hc).elim
      · change (v g).embedding = _ at he
        rw [he] at hc
        exact (ne g g (by simpa using hc.symm)).elim
    · simp [c,Function.extend,h]
  · intro w
    by_cases h : ∃ g, v g = w
    · obtain ⟨g,rfl⟩ := h
      rw [e]
      unfold z
      split <;> simpa using ha g
    · have hp := (norm_nonneg _).trans (ha 1)
      simpa [c,Function.extend,h] using hp
  · intro x g
    change _ = ‖(v g).embedding x - c (v g)‖
    rw [e]
    unfold z
    split
    · rename_i he
      rw [he]
    · rename_i hn
      have he := (InfinitePlace.embedding_mk_eq (centerConjMap τ g)).resolve_left hn
      change (v g).embedding = _ at he
      rw [he]
      change _ = ‖conj (centerConjMap τ g x) - conj (a g)‖
      rw [← map_sub,Complex.norm_conj]
end
end Q484.JointCrystal
