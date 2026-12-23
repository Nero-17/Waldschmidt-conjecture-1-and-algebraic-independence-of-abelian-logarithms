import N50_Tail
import N50_Dyadic
import N50_Divisible

namespace Q484.Spectral
open Real Finset Filter
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

private theorem n50_errors_signed_entry {m b q : ℕ} {l u B : ℝ}
    {I Ω X Y : Type} [Fintype I] (c : I → ℤ) (E Z G : I → Fin m → ℝ)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u)
    (he : ∀ i j, ∃ a : ℤ, E i j = (a : ℝ) / 2 ^ b)
    (hz : ∀ i j, ∃ a : ℤ, Z i j = (a : ℝ) / 2 ^ b)
    (hg : ∀ i j, ∃ a : ℤ, G i j = 2 ^ q * (a : ℝ))
    (V : Finset (Fin m) → Ω → Matrix X Y ℂ) (w : Ω) (x : X) (y : Y)
    (matchV : ∀ s, V s w x y = (maskedEntry univ c E Z G s : ℂ))
    (small : ‖sweepTail l V w x y‖ ≤ B)
    (dy : ∃ z : ℤ, ((∑ i, (c i : ℝ) * sweepETail l (E i) (Z i) (G i) : ℝ) : ℂ) =
      (((z : ℝ) / 2 ^ (b * m) : ℝ) : ℂ)) :
    ∃ p z : ℤ, (∑ i, (c i : ℝ) * ∏ j, (E i j + (Z i j + G i j))) =
      (∑ i, (c i : ℝ) * sweepKept l u (E i) (Z i) (G i)) +
        2 ^ ⌈(u*q-(1-u)*b) * m⌉₊ * (p : ℝ) + (z : ℝ) / 2 ^ (b*m) ∧
      |(z : ℝ) / 2 ^ (b*m)| ≤ B := by
  obtain ⟨_,_,_,p,z₀,_,hz₀,idn⟩ := n50_divisible univ c m b q hq l u hu
    (fun i j => E i j + (Z i j + G i j)) E Z G
    (fun i _ j => by simp) (fun i _ => he i) (fun i _ => hz i) (fun i _ => hg i)
  obtain ⟨z,hz'⟩ := dy
  have h := Complex.ofReal_injective hz'
  refine ⟨p,z,?_,?_⟩
  · rw [← h, hz₀]
    exact idn
  rw [← h, sweepSignedTail]
  let ev : (Ω → Matrix X Y ℂ) →+ ℂ :=
    { toFun := fun A => A w x y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ‖ev (sweepTail l V)‖ ≤ B at small
  have hem (s : Finset (Fin m)) : ev (V s) = (maskedEntry univ c E Z G s : ℂ) := matchV s
  simpa only [sweepTail, map_sum, hem, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs] using small

theorem n50_errors {r R n : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)
    (e : Fin (R * R^(r+2)) ≃ (Fin r → Fin R) × Fin (R^3))
    (E Z G : CellArray c ℝ) (b q : ℕ) (ε l u : ℝ) (hR : 0 < R)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ)) :
    let N := R^(r+2)
    let C := ∑ a, ((P a).sites.card : ℝ) * r * Real.logb 2 (P a).m
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C
    Tendsto rate atTop atTop ∧
    ∃ w : latticeDraw c seq, ∀ x y, ∃ p z : ℤ,
      latticeRawContraction (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
        (latticeSignBits c seq w) y x =
        ((latticeKeptValue c seq e E Z G l u w x y +
          2 ^ ⌈(u*q-(1-u)*b) * ((R*N : ℕ) : ℝ)⌉₊ * (p : ℝ) +
          (z : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
      |(z : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-(rate R) * N) := by
  intro N C rate
  obtain ⟨ht,w,hw⟩ := n50_tail c seq ord e (fun x y => (E x y : ℂ)) b q ε l u hR he hq hu hl
  refine ⟨ht,w,fun x y => ?_⟩
  have hE := latticeErrorDigits c b q E Z G split hZ hG
  let D := shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w)
  let sign := latticeSignBits c seq w
  let a := latticeSample (K := ℝ) c e E
  let d := latticeSample (K := ℝ) c e Z
  let f := latticeSample (K := ℝ) c e G
  obtain ⟨p,z,hp,hz⟩ := n50_errors_signed_entry (l := l) (latticeSignedCoeff D sign x y) a d f hq hu
    (fun _ _ => by unfold a latticeSample; exact hE _ _)
    (fun _ _ => by unfold d latticeSample; exact hZ _ _)
    (fun _ _ => by unfold f latticeSample; exact hG _ _)
    (latticeSweepValue c seq ord e (fun x y => (E x y : ℂ))) w x y
    (fun s => by rw [latticeIdentity c seq ord e E Z G split s w] <;> rfl)
    (hw x y).2 (n50_dyadic c seq e E Z G b q l w split hZ hG x y)
  refine ⟨p,z,?_,hz⟩
  rw [sweepKept_signed e] at hp
  exact (latticeRawContraction_signed D sign y x (e.trans (Equiv.prodComm _ _))
    a d f (latticeSample_split c e E Z G split)).trans (congrArg Complex.ofReal hp)

end Q484.Spectral
