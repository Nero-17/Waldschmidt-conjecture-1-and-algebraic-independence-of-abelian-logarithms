import Q484.JointCrystal.ManyStreamOrdered
import Q484.JointCrystal.ManyPairWindowLetters
import Q484.JointCrystal.ManyPairPrice
import Q484.Main.PrimeStability
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter
open Q484.Division Q484.Readout Q484.MovingCompare
attribute [local instance] primeFact weierstrassAction
open Q484.Smooth Q484.Tensor
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem ManyStreamModels.of_pair_letters {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    {d : ℕ} (h₀ : Fin d ≃ Q484.CrystalFull.Letter ι)
    (A : Frame ℂ) (U : ι → Frame ℂ) (hA : A.det ≠ 0) (hU : ∀ i, (U i).det ≠ 0)
    {e : Words ι m} {initial : Set (Words ι m → ℤ)}
    {p b : ℕ} {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (hb : 0 < b)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e (pairColumn m A U) initial (2*m) p b (d^(2*m)) r (j r) (q r) (P r))
    (primes : ∀ᶠ r in atTop, P r = primeWindowSet (window b r (j r)))
    (hk : 2 ≤ (2*m)) {a : ℝ} (ha : 0 < a) (hchoose : b = 100*(d^(2*m))*(2*m))
    (ha' : a = 1/(b:ℝ)) (C z₀ : ℝ) (d₀ exponent cc : ℕ)
    (hd₀ : 2 ≤ d₀) (hde : d₀ ≤ exponent+135) (he : 3*(10*z₀)+4 ≤ ((exponent+135:ℕ):ℝ))
    (hz : 2*(((2*m:ℕ):ℝ)+65) ≤ z₀) (hz' : ((d₀+10:ℕ):ℝ) ≤ 10*z₀)
    (ell : ∀ i, (E i).IsElliptic)
    (S₀ : Finset ℕ) (hs₀ : ∀ p ∈ S₀, Nat.Prime p)
    (D : ℕ → IntermediateField K Ω) [∀ r, FiniteDimensional K (D r)]
    [∀ r, NumberField (D r)] [∀ r, IsGalois K (D r)] (u : ℕ) :
    let F := fun r => stageSystem (pairColumn m A U) initial (d^(2*m)) (level b (d^(2*m))) (cutoff b) r (j r)
    let N := fun r => (Q484.Main.sampledIndex (F r) (P r) (q r))^(2*m)
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    (∀ᶠ r in atTop, Module.finrank K (D r) ≤ N r ^ u ∧
      unramifiedOutside K (D r) (S₀ ∪ (N r).primeFactors)) →
    (∀ S : Finset ℕ, S₀ ⊆ S → (∀ p ∈ S, Nat.Prime p) →
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (Words ι m → ZMod l.val))
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)), ∀ᶠ r in atTop,
      ∀ [NeZero (N r)] (hq : q r ∣ N r) (hd : ∀ l : ↥(P r), l.val ∣ N r)
        (M : IntermediateField K Ω) [FiniteDimensional K M] [IsGalois K M]
        [NumberField M] [IsScalarTower ℚ K M] [Fintype (M ≃ₐ[K] M)],
        D r ≤ M → Module.finrank K M ≤ N r ^ (u + 4 * (Fintype.card ι + 1)) →
        unramifiedOutside K M (S ∪ (N r).primeFactors) →
        (Module.finrank ℚ M : ℝ) + rootDiscr M ≤
          divisionBoundConstant K S * (N r : ℝ) ^ (u + 4 * (Fintype.card ι + 1) + 1) →
        ∀ ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) (N r),
        (∀ g : Ω ≃ₐ[K] Ω, ρ (g.restrictNormal M) = manyNodeLetterAct betti (N r) (NeZero.ne _) g) →
        (∀ (g : Ω ≃ₐ[K] Ω) x i t, manyNodeDecode betti (N r) (ρ (g.restrictNormal M) x) i t =
          torsionTranslate (N r) g (manyNodeDecode betti (N r) x i t)) →
        let act := (orderedTensor (ZMod (N r)) (Q484.CrystalFull.Letter ι) (2*m)).comp ρ
        Q484.Local.complexBallApproximation M ∧
        ∀ [Nonempty (Fin ⌈X (sampledIndex (F r) (P r) (q r))^3⌉₊)] (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        let H := samplingSubgroup e (P r) hq hd (fun l => pulledGraph (h r l) (z l))
        (Finset.univ.image (fun g : M ≃ₐ[K] M =>
          H.map (act g).toAddEquiv.toAddMonoidHom)).card ≤ N r ^ (4 * (Fintype.card ι + 1)) →
        let s := sampledIndex (F r) (P r) (q r)
        let event := fun g : M ≃ₐ[K] M => complementEvent (W r) (B r) (h r)
          (fun l => reduceRepresentation (hd l) act) (Q484.Scales.count b r (j r)) g z
        (badSet event).Nonempty → ManyPairWindowLetters (n:=m) h₀ A U a C d₀ exponent cc s
          (degree b r (j r)) H act event) →
    ManyStreamModels betti e (pairColumn m A U) initial (2*m) b (d^(2*m)) j q P := by
  intro F N W base build
  let cost := u + 4 * (Fintype.card ι + 1) + 1
  refine ManyStreamModels.of_ordered betti sel a ha'.symm.le ((exponent+135:ℕ):ℝ)
    (by positivity) ((2*m)*cost+1) ell S₀ hs₀ D u base ?_
  intro S sub pr B h
  have top := (curveBoxScales hb sel).m_top
  have ready := manyPairWindowInstalled h₀ A U hA hU hb sel hk ha hchoose ha' C z₀ d₀ exponent cc hd₀ hde he hz hz'
  filter_upwards [build S sub pr B h,ready,primes,eventually_gt_atTop 0,
    top.eventually (eventually_gt_atTop 1),top.eventually (manyPairPrice (2*m) cost (divisionBoundConstant K S))]
    with r data install hp hr hbig paid
  intro nz hq hd M fd gal nf tower fin le rank unram price ρ hρ decode act
  obtain ⟨fw,letters⟩ := data hq hd M le rank unram price ρ hρ decode
  refine ⟨fw,?_⟩
  intro z H bound s event bad
  have hs : 1 < (s : ℝ) := by exact_mod_cast (show 1 < s from hbig)
  have hx : 0 < X s := div_pos (Real.log_pos hs) (Real.log_pos (by norm_num))
  letI : Nonempty (Fin ⌈X s^3⌉₊) := ⟨⟨0,Nat.ceil_pos.mpr (pow_pos hx 3)⟩⟩
  obtain ⟨hK,hdisc⟩ := paid M price
  have ht : 0 < Q484.Scales.count b r (j r) := pow_pos hr _
  have hy : 0 < window b r (j r) := by unfold window; positivity
  have hl : ∀ l ∈ P r, window b r (j r) ≤ l := fun _ hl => (primeWindow_mem (hp ▸ hl)).1.le
  exact install (K:=↥M) (K₀:=K) hq hd (B r) (h r) z act ht hy hl _ hK hdisc (letters z bound bad)

#print axioms ManyStreamModels.of_pair_letters
end Q484.JointCrystal
