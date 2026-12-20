import Q484.HeightFull.ChosenTowerSingle
import Q484.HeightFull.ChosenTowerShift

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Height Q484.Upper Q484.Local MvPolynomial
open Q484.Height.MarkedProjection Q484.CrystalFull Q484.Readout
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4000000
variable {I B F A V : Type} [LinearOrder I] [AddCommGroup B] [Field F] [CharZero F]
    {d N J₀ : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    [Fintype (PairIndex I)] [DecidableEq (PairIndex I)] [Fintype I]
    [Nonempty (MarkParam I (PairIndex I))]
    {L : PsiAxis I → Type}
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "JJ" => PairIndex I

theorem chosenTowerRaw
    (ix : Fin d ≃ Col I JJ) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (coord : B → Fin 3 → F) (root : ZMod N → F)
    (row col : JJ → I) (axis : Sigma L ≃ JJ) (n : ℕ) (g₂ : F)
    (S : PowerSeries F) (small t : I → F)
    (letter : A → MvPolynomial (Unit × P L) F)
    (u₀ : (Fin d → ZMod N) → I → Fin 3 → F)
    (ρ : (Fin d → ZMod N) → JJ → Bool → F)
    (ok : G → Prop) (except : V → A → Finset G) (good : ∀ v u y, y ∉ except v u → ok y)
    (K D : V → Type) [∀ v, NormedField (K v)] [∀ v, NormedField (D v)]
    (σ : ∀ v, F →+* K v) (τ : ∀ v, K v →+* D v) (hτ : ∀ v a, ‖τ v a‖ = ‖a‖)
    (x : ∀ v, MarkParam I JJ → K v) (prec recvHeight : ℝ) :
    let T := fun u => psiManyChartSeries (fun _ => g₂) n row col (fun _ => S) axis (letter u)
    let W := chosenManyGeneratorField (I:=I) (J:=PairIndex I) (n:F) (fun _ => g₂)
    let xx := chosenManyGeneratorPoint (B₀:=fun _ => B) ix (fun _ => β) (fun _ => coord) root
    let gen := fun z => rawPsiManyCoord (xx (Multiplicative.ofAdd z)) n (fun _ => g₂) small t
      row col ix (u₀ z) (ρ z) axis
    let poly₁ := fun u (z : Fin d → ZMod N) k =>
      jetCut ((chosenPsiSeries ix row col W (xx (Multiplicative.ofAdd z))
        (chosenTotalTerms (T u)) (chosenTotalCoeff (T u)) chosenTotalIndex k).layer small) ⌈41*prec⌉₊
    (∀ v, ∃ s : Equiv.Perm G, (∃ R : CoordinateAut (Col I JJ) N, s = orbitGridPerm ix R) ∧
      ∀ u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ →
      ‖(τ v).comp (σ v) (letterCoeff (letter u) (gen y.toAdd) j) - eval (τ v ∘ x v)
        (MvPolynomial.map ((τ v).comp (σ v)) (poly₁ u (s y).toAdd j))‖ ≤ (2:ℝ)^(-40*prec) ∧
      ‖(τ v).comp (σ v) (letterCoeff (letter u) (gen y.toAdd) j)‖ ≤ (2:ℝ)^recvHeight) →
    let series := fun u => psiChartSeries g₂ n row col S axis (letter u)
    let point := chosenGeneratorPoint ix β coord root
    let poly := fun u y k => jetCut ((chosenPsiSeries ix row col (chosenGeneratorField (n:F) g₂)
      (point y) (chosenTotalTerms (series u)) (chosenTotalCoeff (series u)) chosenTotalIndex k).layer small) ⌈41*prec⌉₊
    let entries := fun u (y : G) => letterCoeff (letter u)
      (rawPsiCoord (point y) n g₂ small t row col ix (u₀ y.toAdd) (ρ y.toAdd) axis)
    let values := fun u y k => if ok y then entries u y k else 0
    ∃ shift : V → Equiv.Perm G,
    (∀ v, ∃ R : CoordinateAut (Col I JJ) N, shift v = orbitGridPerm ix R) ∧
      (∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ →
        ‖σ v (values u y j) - eval (x v) (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤
          (2:ℝ)^(-40*prec)) ∧
      ∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J₀ → ‖σ v (values u y j)‖ ≤ (2:ℝ)^recvHeight := by
  intro T W xx gen poly₁ h series point poly entries values
  let g := fun z => rawPsiCoord (point (Multiplicative.ofAdd z)) n g₂ small t row col ix (u₀ z) (ρ z) axis
  have eq : gen = g := by
    funext z
    exact chosenTowerSingleCoord n g₂ t row col ix axis (point (Multiplicative.ofAdd z)) small (u₀ z) (ρ z)
  rw [eq] at h
  obtain ⟨shift,hs,hb⟩ := chosenTowerShift (JJ₀:=J₀) ix β coord root row col axis n g₂ S small
    ⌈41*prec⌉₊ letter g (fun z => ok (Multiplicative.ofAdd z)) except good K D σ τ hτ x prec recvHeight
    (fun _ _ => True) (by
      intro v
      obtain ⟨s,hr,he⟩ := h v
      exact ⟨s,hr,fun _ => he⟩)
  exact ⟨shift,hs,hb (fun _ => trivial)⟩
#print axioms chosenTowerRaw
end Q484.Signed.Direct
