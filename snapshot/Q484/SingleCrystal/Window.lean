import Q484.SingleCrystal.Anchor

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

def CurveTestWindow (e₀ : ℤ) (mp : MarkIndex I J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (U : Matrix (Fin 2) (Fin 2) ℂ) (x : Col I J → ℂ) : Prop :=
  ∀ (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (a : MarkIndex I J ⊕ Fin 5 → ℕ), anchorValue p a ≠ 0 →
    let k := 2 * degreeBound p
    let d := Fintype.card (FrameWord I J k)
    let w := tensorPower k x
    let e : FrameWord I J k := fun _ => .scalar
    let G := symmetryForms (Col I J) k
    ∃ (k₀ l b : ℕ), 0 < k₀ ∧ l.Prime ∧ 0 < b ∧
      ∀ (j q : ℕ → ℕ) (S : ℕ → Finset ℕ),
        Tendsto (fun r => Q484.Main.stageSize d (level b d r) (j r)) atTop atTop →
        Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
        (∀ᶠ r in atTop, DenseSelectedAt e w G k₀ l b d r (j r) (q r) (S r)) →
        (∀ᶠ r in atTop, S r = Q484.Main.primeWindowSet (window b r (j r))) →
        Tendsto (fun r => window b r (j r)) atTop atTop →
        (∀ᶠ r in atTop, ∀ l ∈ S r, window b r (j r) ≤ l) →
        let N := fun r => (Q484.Main.sampledIndex
          (stageSystem w G d (level b d) (cutoff b) r (j r)) (S r) (q r))^k₀
        ∀ [∀ r, ∀ t : ↥(S r), Fact t.val.Prime] [∀ r, NeZero (N r)],
        (∀ r, ∀ t : ↥(S r), t.val ∣ N r) →
        (∀ R T : ℕ, ∀ᶠ r in atTop, ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧
          R * prevBits b r (j r) + T < P.card ∧
          curveTests (fun a : J => a.val.1) (fun a => a.val.2) e₀ k
            (stageSystem w G d (level b d) (cutoff b) r (j r)) P) ∧
        ∃ D : ℕ, 0 < D ∧ ∀ᶠ r in atTop,
          let F := stageSystem w G d (level b d) (cutoff b) r (j r)
          let m := Q484.Main.sampledIndex F (S r) (q r)
          ∀ y : Node I J (m^D), (∀ i, (y i).val = a i) →
          ∃ (c : Node I J (m^D) → Cross I J ℂ) (c₀ z : Cross I J K),
            Nonempty (Arithmetic (equationSpace ℂ F) (frameForm (coeff p))
              (physicalJet k U c (gridValue p) y) m
              (receivingJet p mp B c₀ z y =
                Q484.Readout.pureCoordinates k (jetDirection I J K)))

theorem CurveTestWindow.physical (e₀ : ℤ) (mp : MarkIndex I J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (U V : Matrix (Fin 2) (Fin 2) ℂ) (x : Col I J → ℂ)
    (he : U.det = V.det) (hu : U.det ≠ 0)
    (hx : ∀ t, pureColumn t → x t = unmarkedColumns V U t)
    (data : CurveTestWindow e₀ mp B U x) : PhysicalByDegree mp B U := by
  apply physical_of_curveTests (fun a : J => a.val.1) (fun a => a.val.2) e₀ mp B U V x he hu hx

  intro p a ha R T
  let k := 2 * degreeBound p
  let e : FrameWord I J k := fun _ => .scalar
  let G := symmetryForms (Col I J) k
  let w := tensorPower k x
  have hw : w e ≠ 0 := by
    change tensorPower k x (fun _ => .scalar) ≠ 0
    rw [curve_scalar_tensor k U V x hx]
    exact pow_ne_zero k hu
  obtain ⟨k₀,l,b,hk,hl,hb,models⟩ := data p a ha
  let P := fun r j => Q484.Main.primeWindowSet (window b r j)
  have hP : ∀ᶠ r in atTop, ∀ j < Fintype.card (FrameWord I J k),
      P r j ⊆ Q484.Main.primeWindowSet (window b r j) ∧
      (1 : ℝ) * ((Q484.Main.primeWindowSet (window b r j)).card : ℝ) ≤ ((P r j).card : ℝ) :=
    Eventually.of_forall fun _ _ _ => ⟨fun _ h => h, by simp [P]⟩
  obtain ⟨j,q,ht,hd,sel⟩ := dense_selected_sequence e w hw G
    (fun _ hf i => Q484.Main.symmetric_form_bound hf i) (curve_symmetry_zero k x)
    hk hl rfl hb one_pos P hP
  obtain ⟨Q,S,tail,selQ,primes,nz,dvd,hwTop,lower⟩ := curve_pool_tail hb sel (by
    filter_upwards [hP,sel] with r hp hs
    exact (hp _ hs.stage).1)
  letI := primes
  letI := nz
  obtain ⟨tests,D,hD,arith⟩ := models j Q S ht hd selQ
    (tail.mono fun _ h => h.2) hwTop lower dvd
  have ⟨htop,anchor⟩ := selected_anchor a hD hb ht (k₀ := k₀) (l := l)
    (e := e) (w := w) (G := G) (j := j) (q := Q) (S := S) (by exact selQ)
  refine ⟨D,1,?_⟩
  intro hneg
  let F := fun r => stageSystem (tensorPower (2 * degreeBound p) x) G
    (Fintype.card (FrameWord I J (2 * degreeBound p)))
    (level b (Fintype.card (FrameWord I J (2 * degreeBound p)))) (cutoff b) r (j r)
  let m := fun r => Q484.Main.sampledIndex (F r) (S r) (Q r)
  obtain ⟨r,hsel,har,htest,⟨hbits,⟨v,hv,herr⟩,y,hy,_⟩,hno⟩ :=
    (selQ.and (arith.and ((tests R T).and (anchor.and (htop.eventually hneg))))).exists
  obtain ⟨c,c₀,z,hari⟩ := har y hy
  obtain ⟨U',hs,hcard,hact⟩ := htest
  exact hno ⟨(m r)^D,le_rfl,y,hy,F r,U',prevBits b r (j r),v,c,c₀,z,hsel.rows,
    by simpa only [one_mul] using hbits,hs,hcard,hact,hv,herr,hari⟩

#print axioms CurveTestWindow.physical
end Q484.JointCrystal
