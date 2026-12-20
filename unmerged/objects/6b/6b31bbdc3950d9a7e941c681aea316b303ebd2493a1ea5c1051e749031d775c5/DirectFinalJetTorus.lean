import Q484.SignedFull.DirectFinalJetMap
import Q484.MixedFull.TorusJetPolynomial

namespace Q484.Signed.Direct
open Q484.Crystal Q484.JointCrystal Q484.Mixed MvPolynomial
noncomputable section
variable {I J S F K : Type} [Field F] [Field K] [Fintype J] [Fintype (Col I J)]
    [DecidableEq (Col I J)] {n : ℕ}
    (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : J → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J S) F)
    (e : Fin n ≃ Col I J) (a : J → ℤ)

def finalJetTorusWeight (i : Fin n) : MvPolynomial (FinalParam I J S) F :=
  ∑ t, C (a t : F) * finalJetMatrix F curve u₀ n₀ row col χ q₀ (.center t) (e i)

theorem finalJetTorusWeight_eval (σ : F →+* K) (m : MarkIndex I J → K)
    (B : S → Matrix (Fin 2) (Fin 2) K) (i : Fin n) :
    let φ := eval₂Hom σ (manyEntries m B)
    φ (finalJetTorusWeight curve u₀ n₀ row col χ q₀ e a i) =
      ∑ t, (a t : K) * ((Pi.single (e i) 1 : Col I J → K) (.center t) -
        φ (χ (col t)) * (Pi.single (e i) 1 : Col I J → K) (.log (row t) 0) +
        φ (q₀ (col t)) * (Pi.single (e i) 1 : Col I J → K) (.log (row t) 1) -
        n₀ * (Pi.single (e i) 1 : Col I J → K) .scalar * m (.inr t)) := by
  intro φ
  unfold finalJetTorusWeight φ
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul,finalJetMatrix_map_entry]
  simp [transportedJet]

def finalJetTorusPolynomial (ρ : J → Fˣ) (k : Fin n → ℕ) :
    MvPolynomial (FinalParam I J S) F :=
  C (∏ t, (ρ t : F)^a t) * ∏ i, (finalJetTorusWeight curve u₀ n₀ row col χ q₀ e a i ^ k i *
    C (((k i).factorial : F)⁻¹))

theorem finalJetTorusPolynomial_eval (ρ : J → Fˣ) (k : Fin n → ℕ)
    (σ : F →+* K) (m : MarkIndex I J → K) (B : S → Matrix (Fin 2) (Fin 2) K) :
    let φ := eval₂Hom σ (manyEntries m B)
    φ (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a ρ k) =
      torusJet (fun t => Units.map σ.toMonoidHom (ρ t)) a
        (fun i => ∑ t, (a t : K) * transportedJet B curve n₀ (fun t j => m (.inl (t,j)))
          (fun t => m (.inr t)) row col (φ ∘ χ) (φ ∘ q₀)
          (Pi.single (e i) 1) u₀ (.center t)) k := by
  intro φ
  have hc (x : F) : φ (C x) = σ x := by simp [φ]
  unfold finalJetTorusPolynomial torusJet
  rw [map_mul,hc,map_prod,map_prod]
  congr 1
  · exact Finset.prod_congr rfl fun t _ => map_zpow₀ σ _ _
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul,map_pow,hc,map_inv₀,map_natCast,div_eq_mul_inv]
    have hw := finalJetTorusWeight_eval curve u₀ n₀ row col χ q₀ e a σ m B i
    exact congrArg (fun x : K => x ^ k i * ((k i).factorial : K)⁻¹) hw

#print axioms finalJetTorusPolynomial_eval
#print axioms finalJetTorusWeight_eval
end
end Q484.Signed.Direct
