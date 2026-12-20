import Q484.HeightFull.N7ScaledAvoidance
import Q484.HeightFull.N7TotalAvoidance
import Q484.SignedFull.PoincareScaled
import Q484.SignedFull.SingleFullSamplingV7
import Q484.Stopping.ActualSampling
import Q484.SignedFull.ScaledRank
import Q484.SignedFull.ScaledPool

namespace Q484.Signed
open Q484.Height Q484.Crystal Q484.Readout Q484.Main Q484.Stopping Q484.Scales Filter
open scoped Classical

variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 1500000 in
theorem n7JointAvoidance (r d : ℕ)
    (hd : d = Fintype.card (MarkWord I J (2*r)))
    (w : Col I J → ℂ) (hw : w .scalar ≠ 0) {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, markStopped r d w (cutoff b t) (level b d t) (j t))
    (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    let h := pureCoordinates (2*r) w
    let e := fun _ : Fin (2*r) => (Col.scalar : Col I J)
    let F := fun t => stageForms (symmetryForms (Col I J) (2*r)) h (cutoff b t)
      (stageError d (level b d t)) (j t)
    let P := scaledPool b j
    ∃ bit : ℕ → ℕ,
      (∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ (2:ℤ)^(bit t)) ∧
      (∀ q : ℕ, ∀ᶠ t in atTop, 2*(q + bit t*(d+1)) ≤ (P t).card) ∧
      (∀ᶠ t in atTop, (P t).Nonempty) ∧
    ∃ seq aux : ℕ → ℕ, PaperScale seq (fun t => degree b t (j t)) ∧
      (∀ t, NeZero (seq t ^ k)) ∧ (∀ t, aux t ∣ seq t ^ k) ∧
      (∀ t, ∀ l : ↥(P t), l.val ∣ seq t ^ k) ∧
      ∀ᶠ t in atTop, seq t = sampledIndex (F t) (P t) (aux t) ∧
      ConditionedAt e h (F t) (P t) p k (stageSize d (level b d t) (j t)) (aux t) ∧
      let L := ∏ l ∈ P t, l
      let s := primeInts (P t)
      L < 2 ^ (window b t (j t) ^ 2) ∧
        ∀ C : ℤ → Submodule ℤ ((MarkWord I J (2*r)) → ℤ),
        (∀ l ∈ s, ∀ v, l • v ∈ C l) → (∀ l ∈ s, integralSolutions (F t) ⊔ C l = ⊤) →
        ∀ N : ℤ, 0 < N → ∀ a : (MarkWord I J (2*r)) → ℤ, a ≠ 0 → (∀ i, |a i| < N) →
        (∀ v : (MarkWord I J (2*r)) → ℤ, (aux t : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) → N ∣ ∑ i, a i * v i) →
        ‖(N : ℂ) * h e / L‖ * radius d (level b d t) (j t) (h e) ≤ ‖integralForm ℂ a h‖ := by
  intro h e F P
  have hj : ∀ᶠ t in atTop, j t < d := stop.mono fun _ hs => hs.1
  obtain ⟨bit,hsmall,many,nonempty,sampling⟩ := n7ScaledAvoidance r d hd w hw hb stop p k hp hk
  refine ⟨bit,hsmall,many,nonempty,?_⟩
  obtain ⟨q,sel⟩ := choose_nat_eventually (P := fun t q =>
      ConditionedAt e h (F t) (P t) p k (stageSize d (level b d t) (j t)) q ∧
      let L := ∏ l ∈ P t, l
      let s := primeInts (P t)
      L < 2 ^ (window b t (j t) ^ 2) ∧
        ∀ C : ℤ → Submodule ℤ ((MarkWord I J (2*r)) → ℤ),
        (∀ l ∈ s, ∀ v, l • v ∈ C l) → (∀ l ∈ s, integralSolutions (F t) ⊔ C l = ⊤) →
        ∀ N : ℤ, 0 < N → ∀ a : (MarkWord I J (2*r)) → ℤ, a ≠ 0 → (∀ i, |a i| < N) →
        (∀ v : (MarkWord I J (2*r)) → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) → N ∣ ∑ i, a i * v i) →
        ‖(N : ℂ) * h e / L‖ * radius d (level b d t) (j t) (h e) ≤ ‖integralForm ℂ a h‖) sampling
  obtain ⟨seq,aux,scale,nz,hq,hdvd,eq,selected⟩ := n7TotalAvoidance
    (e:=e) (x:=h) (F:=F) (P:=P) (p:=p) (q:=q) hb hj hk
    (fun _ _ hl => (Finset.mem_filter.mp hl).2) (sel.mono fun _ hs => hs.1)
  refine ⟨seq,aux,scale,nz,hq,hdvd,?_⟩
  filter_upwards [eq,selected,sel] with t haux ht hsel
  refine ⟨ht.1,ht.2,?_⟩
  rw [haux]
  exact hsel.2
#print axioms n7JointAvoidance
end Q484.Signed
