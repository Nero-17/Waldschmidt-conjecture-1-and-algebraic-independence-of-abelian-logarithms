import Q484.SignedFull.DirectPsiManyChooseShift
import Q484.SignedFull.DirectPsiManyRawLiftReady

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Height Q484.Upper Q484.Local MvPolynomial
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Readout
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3000000
variable {I B F A V : Type} [LinearOrder I] [AddCommGroup B] [Field F] [CharZero F]
    {d N JJ₀ : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    [Fintype (PairIndex I)] [DecidableEq (PairIndex I)] [Fintype I]
    [Nonempty (MarkParam I (PairIndex I))]
    {L : PsiAxis I → Type}
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "JJ" => PairIndex I

theorem chosenTowerShift
    (ix : Fin d ≃ Col I JJ) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (coord : B → Fin 3 → F) (root : ZMod N → F)
    (row col : JJ → I) (axis : Sigma L ≃ JJ) (n : ℕ) (g₂ : F)
    (S : PowerSeries F) (small : I → F) (cut : ℕ)
    (letter : A → MvPolynomial (Unit × P L) F)
    (gen : (Fin d → ZMod N) → Unit × P L → (Fin d → ℕ) → F)
    (ok : (Fin d → ZMod N) → Prop) [DecidablePred ok]
    (except : V → A → Finset G) (good : ∀ v u y, y ∉ except v u → ok y.toAdd)
    (K D : V → Type) [∀ v, NormedField (K v)] [∀ v, NormedField (D v)]
    (σ : ∀ v, F →+* K v) (τ : ∀ v, K v →+* D v) (hτ : ∀ v a, ‖τ v a‖ = ‖a‖)
    (x : ∀ v, MarkParam I JJ → K v) (prec recvHeight : ℝ)
    (Geom : V → Equiv.Perm G → Prop) :
    let T := fun u => psiManyChartSeries (fun _ => g₂) n row col (fun _ => S) axis (letter u)
    let W := chosenManyGeneratorField (I:=I) (J:=PairIndex I) (n:F) (fun _ => g₂)
    let xx := chosenManyGeneratorPoint (B₀:=fun _ => B) ix (fun _ => β) (fun _ => coord) root
    let poly₁ := fun u (z : Fin d → ZMod N) k =>
      jetCut ((chosenPsiSeries ix row col W (xx (Multiplicative.ofAdd z))
        (chosenTotalTerms (T u)) (chosenTotalCoeff (T u)) chosenTotalIndex k).layer small) cut
    (∀ v, ∃ s : Equiv.Perm G, (∃ R : CoordinateAut (Col I JJ) N, s = orbitGridPerm ix R) ∧
      (Geom v s → ∀ u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ JJ₀ →
      ‖(τ v).comp (σ v) (letterCoeff (letter u) (gen y.toAdd) j) - eval (τ v ∘ x v)
        (MvPolynomial.map ((τ v).comp (σ v)) (poly₁ u (s y).toAdd j))‖ ≤ (2:ℝ)^(-40*prec) ∧
      ‖(τ v).comp (σ v) (letterCoeff (letter u) (gen y.toAdd) j)‖ ≤ (2:ℝ)^recvHeight)) →
    let series := fun u => psiChartSeries g₂ n row col S axis (letter u)
    let point := chosenGeneratorPoint ix β coord root
    let poly := fun u y k => jetCut ((chosenPsiSeries ix row col (chosenGeneratorField (n:F) g₂)
      (point y) (chosenTotalTerms (series u)) (chosenTotalCoeff (series u)) chosenTotalIndex k).layer small) cut
    let values := fun u (y : G) k => if ok y.toAdd then letterCoeff (letter u) (gen y.toAdd) k else 0
    ∃ shift : V → Equiv.Perm G,
    (∀ v, ∃ R : CoordinateAut (Col I JJ) N, shift v = orbitGridPerm ix R) ∧
    ((∀ v, Geom v (shift v)) →
      (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ JJ₀ →
        ‖σ v (values u y j) - eval (x v) (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤
          (2:ℝ)^(-40*prec)) ∧
      ∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ JJ₀ → ‖σ v (values u y j)‖ ≤ (2:ℝ)^recvHeight) := by
  intro T W xx poly₁ h series point poly values
  obtain ⟨shift,hshift,bound⟩ := psiManyChooseShift (J:=JJ₀) K D σ τ x letter gen poly₁ prec recvHeight
    except (fun _ s => ∃ R : CoordinateAut (Col I JJ) N, s = orbitGridPerm ix R) Geom h
  refine ⟨shift,hshift,fun geo => ⟨?_,?_⟩⟩
  · intro v u y hy j hj
    have hv : values u y j = letterCoeff (letter u) (gen y.toAdd) j := if_pos (good v u y hy)
    rw [hv,← hτ v,map_sub,psiRawEvalLift]
    exact (bound geo v u y hy j hj).1
  · intro v u y hy j hj
    have hv : values u y j = letterCoeff (letter u) (gen y.toAdd) j := if_pos (good v u y hy)
    rw [hv,← hτ v]
    exact (bound geo v u y hy j hj).2

#print axioms chosenTowerShift
end Q484.Signed.Direct

