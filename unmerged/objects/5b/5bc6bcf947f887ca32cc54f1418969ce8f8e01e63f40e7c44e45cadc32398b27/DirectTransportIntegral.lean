import Q484.SignedFull.DirectRegManyTransport
import Q484.HeightFull.ChosenIdealWord

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal NumberField Matrix MvPolynomial
variable {I J S V F : Type} [Field F] [NumberField F]
set_option maxHeartbeats 2200000

theorem transportedJet_integral
    (B : S → Matrix (Fin 2) (Fin 2) (MvPolynomial V F)) (curve : I → S) (n : ℕ)
    (l : I → Fin 2 → MvPolynomial V F) (g : J → MvPolynomial V F)
    (row col : J → I) (χ q : I → MvPolynomial V F)
    (x : Col I J → MvPolynomial V F) (u : S)
    (hB : ∀ s i j, gridIdealClear ⊤ (B s i j)) (hl : ∀ i a, gridIdealClear ⊤ (l i a))
    (hg : ∀ t, gridIdealClear ⊤ (g t)) (hχ : ∀ i, gridIdealClear ⊤ (χ i))
    (hq : ∀ i, gridIdealClear ⊤ (q i)) (hx : ∀ j, gridIdealClear ⊤ (x j))
    (j : Col I J) : gridIdealClear ⊤ (transportedJet B curve n l g row col χ q x u j) := by
  have mul {a b : MvPolynomial V F} (ha : gridIdealClear ⊤ a) (hb : gridIdealClear ⊤ b) :
      gridIdealClear ⊤ (a*b) := by simpa using ha.mul hb
  have sub {a b : MvPolynomial V F} (ha : gridIdealClear ⊤ a) (hb : gridIdealClear ⊤ b) :
      gridIdealClear ⊤ (a-b) := by
    intro m z hz
    obtain ⟨a',ha'⟩ := ha m z hz
    obtain ⟨b',hb'⟩ := hb m z hz
    refine ⟨a'-b',?_⟩
    rw [coeff_sub, mul_sub, ha', hb', map_sub]
  have hn : gridIdealClear ⊤ (n : MvPolynomial V F) := by
    rw [← map_natCast (C : F →+* MvPolynomial V F)]
    exact gridIdealClear.of_scalar (fun z _ => ⟨z * n, by simp⟩)
  cases j with
  | scalar => exact hx _
  | fixed a b => exact hx _
  | log i a =>
    simp only [transportedJet, mulVec, dotProduct]
    exact gridIdealClear.sum _ _ _ fun b _ => mul (hB _ _ _) (sub (hx _) (mul (mul hn (hx _)) (hl i b)))
  | moving a b =>
    simp only [transportedJet, mulVec, dotProduct]
    exact gridIdealClear.sum _ _ _ fun j _ => mul (hB _ _ _) (hx _)
  | center t =>
    simp only [transportedJet]
    exact sub ((sub (hx _) (mul (hχ _) (hx _))).add (mul (hq _) (hx _))) (mul (mul hn (hx _)) (hg _))

theorem integral_substitution {T : Type} (z : T → MvPolynomial V F)
    (hz : ∀ j, gridIdealClear ⊤ (z j)) {D : Ideal (𝓞 F)} {p : MvPolynomial T F}
    (hp : gridIdealClear D p) : gridIdealClear D (aeval z p) := by
  choose w hw using fun j => (hz j).integralLift (a:=1) (by simp)
  let φ := algebraMap (𝓞 F) F
  have eq (j : T) : z j = MvPolynomial.map φ (w j) := by simpa [φ] using hw j
  have commute (b : MvPolynomial T (𝓞 F)) :
      aeval z (MvPolynomial.map φ b) = MvPolynomial.map φ (aeval w b) := by
    induction b using MvPolynomial.induction_on with
    | C a => simp [aeval_C]
    | add p q h k => simp only [map_add,h,k]
    | mul_X p i h => rw [map_mul,map_X,map_mul,aeval_X,h,map_mul,aeval_X,map_mul,eq i]
  intro m a ha
  obtain ⟨b,hb⟩ := hp.integralLift ha
  refine ⟨(aeval w b).coeff m, ?_⟩
  change φ a * (aeval z p).coeff m = φ ((aeval w b).coeff m)
  rw [← coeff_C_mul, ← coeff_map, ← commute, ← hb, map_mul, aeval_C]
  rfl

#print axioms transportedJet_integral
#print axioms integral_substitution
end Q484.Signed.Direct
