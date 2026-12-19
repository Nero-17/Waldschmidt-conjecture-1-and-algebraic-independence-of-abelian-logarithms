import Q484.HeightFull.JetBaseValue
import Q484.HeightFull.JetDenValue

namespace Q484.HeightFull
open Q484.Height Q484.Mixed Q484.Smooth Q484.Readout MvPolynomial
open scoped Classical NumberField
noncomputable section

variable {T P K F U : Type} [Fintype T] [Fintype P] [Field K] [Field F] [Algebra K F]
    {n : ℕ} (denom : T → P) (W : Fin n → T × P → MvPolynomial (T × P) K)
    (q : U → MvPolynomial (T × P) K)

def jetAtPoint (point : T → P → F) (u : U) (k : Fin n → ℕ) : F :=
  if ∀ t, point t (denom t) ≠ 0 then orbitBaseJet denom point (mixedJetPoly W q u k) else 0

theorem jetAtPoint_on (point : T → P → F) (h : ∀ t, point t (denom t) ≠ 0)
    (u : U) (k : Fin n → ℕ) :
    jetAtPoint denom W q point u k = orbitBaseJet denom point (mixedJetPoly W q u k) :=
  if_pos h

theorem jetAtPoint_eval (point : T → P → F) (u : U) (k : Fin n → ℕ) :
    jetAtPoint denom W q point u k = 0 ∨
    eval (fun j : T × P => point j.1 j.2 / point j.1 (denom j.1))
      (mixedJetPoly (fun i j => MvPolynomial.map (algebraMap K F) (W i j))
        (fun v => MvPolynomial.map (algebraMap K F) (q v)) u k) = jetAtPoint denom W q point u k := by
  unfold jetAtPoint
  split
  · exact .inr (orbitBaseJet_mixed denom point W q u k).symm
  · exact .inl rfl

private theorem jet_map_degree {σ : Type} (φ : K →+* F) (p : MvPolynomial σ K) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro m hm
  apply le_totalDegree (p := p)
  rw [mem_support_iff,coeff_map] at hm
  exact mem_support_iff.mpr (fun h => hm (by rw [h,map_zero]))

theorem jetAtPoint_den [NumberField F] (point : T → P → F)
    (J d e : ℕ) (I B H : Ideal (𝓞 F))
    (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : ∀ u m, IdealClears I (algebraMap K F ((q u).coeff m)))
    (hw : ∀ i j m, IdealClears B (algebraMap K F ((W i j).coeff m)))
    (hx : ∀ j : T × P, IdealClears H (point j.1 j.2 / point j.1 (denom j.1)))
    (u : U) (k : Fin n → ℕ) (hk : (∑ i,k i) ≤ J) :
    IdealClears (I * H^d * (B * H^e)^J * factorialIdeal J) (jetAtPoint denom W q point u k) := by
  rcases jetAtPoint_eval denom W q point u k with h|h
  · rw [h]
    intro z _
    exact ⟨0, by simp⟩
  rw [← h]
  exact mixedJetPoly_den _ _ _ J d e I B H
    (fun v => (jet_map_degree _ _).trans (hd v))
    (fun i j => (jet_map_degree _ _).trans (he i j))
    (fun v m => by rw [coeff_map]; exact hq v m)
    (fun i j m => by rw [coeff_map]; exact hw i j m) hx u k hk

#print axioms jetAtPoint_eval
#print axioms jetAtPoint_den
end
end Q484.HeightFull
