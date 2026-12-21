import Q484.CrystalFull.JetHeightMany

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {ι σ τ F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]

omit [CharZero F] [CharZero K] in
theorem jetManyFlow_rename (φ : F →+* K)
    (g : JetManyCoordinates ι σ → MvPowerSeries (Option τ) K)
    (s : σ) (P : MvPolynomial (HorizontalCoordinates ι) F) :
    jetEval φ g (MvPolynomial.rename (jetManySlot s) P) =
      jetEval φ (g ∘ jetManySlot s) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [jetEval]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    simp [jetEval]

variable [IsUltrametricDist K] [Fintype ι] [Fintype σ] [Fintype τ]

set_option maxHeartbeats 2500000 in
theorem jetManyFlow (φ : F →+* K) (c : ι → σ) (A B : σ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0) {u : K}
    (a : ι → JetFrameData τ K u) (z : ι × Fin 3 → PowerSeries K)
    {Ω G : ι → Type*} [∀ i, Field (Ω i)] [∀ i, CharZero (Ω i)]
    [∀ i, Algebra K (Ω i)] [∀ i, AddCommGroup (G i)] :
    let r := fun s => jetStandardBase (σ:=τ) φ (A s) (B s) (h s)
    ∀ (q : ∀ i, JetMarkedSection K (Ω i) (G i) (z (i,0)) (z (i,1)) (z (i,2))
      (a i).c.val (r (c i)).B (r (c i)).α (r (c i)).β)
    (hc : ∀ i, (a i).c.val = (r (c i)).c)
    (hl : ∀ i, (a i).L.map PowerSeries.derivative =
      !![(r (c i)).α,(r (c i)).β;-(r (c i)).k,-(r (c i)).α] * (a i).L),
    ∃ g : JetManyCoordinates ι σ → MvPowerSeries (Option τ) K,
      g (.inr none) = X none ∧
      (∀ s, g (.inr (some s)) = jetULift ((r s).w true)) ∧
      (∀ ij, jetZeroRestriction (g (.inl ij)) = z ij) ∧
      (∀ i, jetFrameAlong (a i) (fun j => g (.inl (i,j)))) ∧
      (∀ i, pderiv none (g i) = jetEval φ g (jetManyField c A B (MvPolynomial.X i))) := by
  intro r q hc hl
  choose f hf along dx dy db using fun i => JetMarkedSection.jets (a i)
    (fun j => z (i,j)) (r (c i)).B (r (c i)).α (r (c i)).β (r (c i)).k (r (c i)).l
    (q i) (by rw [hc i]; exact (r (c i)).hk) (r (c i)).hl (hl i)
  let g : JetManyCoordinates ι σ → MvPowerSeries (Option τ) K :=
    Sum.elim (fun ij => f ij.1 ij.2) (fun t => t.elim (X none) (fun s => jetULift ((r s).w true)))
  refine ⟨g,rfl,fun _ => rfl,fun ij => hf ij.1 ij.2,along,?_⟩
  have base (s : σ) : (g ∘ jetManySlot s) ∘ Sum.inr = jetULift ∘ (r s).w := by
    funext b
    cases b
    · change (X none : MvPowerSeries (Option τ) K) = jetULift ((r s).w false)
      rw [(r s).x,jetULift_X]
    · rfl
  intro j
  rw [jetManyField,polynomialField_X]
  rcases j with ⟨i,t⟩ | (_ | s)
  · change pderiv none (f i t) = jetEval φ g (MvPolynomial.rename (jetManySlot (c i))
      ((r (c i)).field (ι := ι) (MvPolynomial.X (.inl (i,t)))))
    rw [jetManyFlow_rename,JetBaseData.field,polynomialField_X]
    fin_cases t <;> simp only [horizontalField,map_mul,map_sub,map_add,map_pow,map_ofNat,
      jetEval_rename,jetEval_X,jetEval_C,base,(r (c i)).hα,(r (c i)).hβ,(r (c i)).hC,(r (c i)).hK]
    · exact dx i
    · rw [← hc i]
      exact dy i
    · change pderiv none (f i 2) = _
      rw [db i]
      have e : jetULift (σ := τ) (r (c i)).l * 2 = jetULift (r (c i)).β := by
        rw [mul_comm,← map_ofNat (jetULift (σ := τ)) 2,← map_mul,(r (c i)).hl]
      have e' : (2 : MvPowerSeries (Option τ) K) * C (φ (2:F)⁻¹) = 1 := by
        rw [← map_ofNat C 2,← map_mul,← map_ofNat φ 2,← map_mul,mul_inv_cancel₀
          (by norm_num : (2:F) ≠ 0),map_one,map_one]
      change _ = (jetULift (r (c i)).β * f i 0 - jetULift (r (c i)).α) * f i 2 -
        jetULift (r (c i)).β * f i 1 * C (φ (2:F)⁻¹)
      rw [← e]
      linear_combination jetULift (r (c i)).l * f i 1 * e'
  · change pderiv none (X none : MvPowerSeries (Option τ) K) = jetEval φ g 1
    rw [pderiv_X_self,map_one]
  · change pderiv none (jetULift ((r s).w true)) = jetEval φ g
      (MvPolynomial.rename (jetManySlot s) ((r s).field (ι := ι) (MvPolynomial.X (.inr true))))
    rw [jetManyFlow_rename,JetBaseData.field,polynomialField_X]
    simp only [horizontalField,jetEval_rename,base]
    exact (r s).dw

end Q484.CrystalFull
