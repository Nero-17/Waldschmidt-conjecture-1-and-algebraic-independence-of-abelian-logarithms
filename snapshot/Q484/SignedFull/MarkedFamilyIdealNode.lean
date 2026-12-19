import Q484.SignedFull.MarkedFamilyIdeal
import Q484.SignedFull.MarkedFamilyShift
namespace Q484.HeightGrid
open NumberField Module Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Q484.Smooth Q484.Tensor Q484.Height
open scoped NumberField
variable {F I J V : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem cm_chart_ideal_node [Fintype V] (row col : J → I) (scale : ℕ)
    (u : V → Option (MarkIndex I J)) (D : MvPolynomial V F)
    (G : Ideal (𝓞 F)) (h : ∀ d, IdealClears G (D.coeff d))
    {L : ℕ} (x : MarkParam I J → Fin L) :
    IdealClears G (eval (fun k => gridNode F (x k)) (rename id (chartSubstitution row col scale u D))) := by
  rw [rename_id,AlgHom.id_apply,signedSite_eval,MvPolynomial.eval_eq']
  refine IdealClears.sum fun d _ => ?_
  intro a ha
  obtain ⟨b,hb⟩ := h d a ha
  refine ⟨b * ∏ i, (signedSite row col scale u x i : 𝓞 F) ^ d i, ?_⟩
  rw [← mul_assoc,hb,map_mul,map_prod]
  simp only [map_pow,map_intCast]

theorem cm_contract_ideal (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (ρ : V → MarkParam I J) (D : MvPolynomial V F)
    (T : Word I J r → MvPolynomial (MarkParam I J) F)
    (G : Ideal (𝓞 F)) {n b L : ℕ} (x : MarkParam I J → Fin L)
    (h : IdealClears G (eval (fun k => gridNode F (x k)) (rename ρ D)))
    (ht : ∀ w, clearsGrid n (T w))
    (hc : ∀ w, clearsGrid b (coefficients row col r f a F w)) :
    IdealClears (G * Ideal.span {(n : 𝓞 F)} * Ideal.span {(b : 𝓞 F)})
      (eval (fun k => gridNode F (x k)) (contract row col r f a (chartWords r ρ D T))) := by
  let H := G * Ideal.span {(n : 𝓞 F)}
  let φ := eval (fun k => gridNode F (x k))
  have t (w) : IdealClears H (φ (T w)) :=
    (cm_clear_eval (ht w) x).restrict Ideal.mul_le_right
  have aux : IdealClears H (φ (∑ l, T l * C (pureCoordinates (2*r) (direction I J F) l))) := by
    rw [map_sum]
    refine IdealClears.sum fun l _ => ?_
    have dir (j : Col I J) : direction I J F j = 0 ∨ direction I J F j = 1 := by
      cases j <;> simp [direction, rawFrame, Matrix.one_apply] <;> tauto
    by_cases hz : ∃ i, direction I J F (l i) = 0
    · obtain ⟨i,hi⟩ := hz
      have hzero : pureCoordinates (2*r) (direction I J F) l = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      exact fun _ _ => ⟨0, by simp [hzero]⟩
    · have ho : pureCoordinates (2*r) (direction I J F) l = 1 :=
        Finset.prod_eq_one fun i _ => (dir (l i)).resolve_left fun e => hz ⟨i,e⟩
      simpa only [ho,map_one,mul_one] using t l
  unfold contract
  rw [map_sum]
  refine IdealClears.sum fun w _ => ?_
  rw [map_mul]
  refine IdealClears.mul ?_ (cm_clear_eval (hc w) x)
  unfold chartWords
  split
  · rw [map_add,map_sub]
    refine (t w).add ?_
    intro y hy
    obtain ⟨p,hp⟩ := h y (Ideal.mul_le_left hy)
    obtain ⟨q,hq⟩ := aux y hy
    exact ⟨p-q, by rw [mul_sub,hp,hq,map_sub]⟩
  · simpa using t w

end Q484.HeightGrid
