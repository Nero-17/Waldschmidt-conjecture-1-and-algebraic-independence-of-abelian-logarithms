import Q484.HeightFull.ChosenLocalIdeals
import Q484.HeightFull.Rank61SingleRawSample
import Q484.MixedFull.ProductJetEnvelope
namespace Q484.Signed.Direct
open Q484.Smooth Q484.HeightGrid Q484.Height Q484.Crystal Q484.Local Q484.JointCrystal Q484.Division
open Q484.Height.MarkedProjection NumberField IsDedekindDomain Finset
open scoped NumberField Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem rank61SingleRawIdeals {I J F K V T : Type} [Fintype I] [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] {N d D m : ℕ} [NeZero N]
    (idx : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J)
    (t : Fin (N^2) ↪ ZMod N × ZMod N) (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {L : T → Type} (ok : (Fin D → ZMod N) → Prop)
    (vals : (Fin D → ZMod N) → Values (F:=F) L)
    (raw : (Fin D → ZMod N) → V → F)
    (sub : ∀ y, ok y → ∀ j, ∃ k, ratio (point (ok y) (vals y)) k = raw y j)
    (b : FinitePlace F → ℝ) (U A : ℝ) (c₀ c₁ c₂ c q : ℕ) [NeZero m]
    (hq : 0 < q) (hc : c ≤ m^2) (hc₀ : 1 ≤ c)
    (hp : 3 * (m^2*m^2) < N^2)
    (ht : 3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (Fin d → ZMod N)) * (m^2).choose c) < q^c)
    (hr₀ : c₀*q ≤ N^2) (hf₁ : c₁ ≤ c) (ha₂ : c₂*q ≤ N^2) :
    let recv := receivingPlaces F place
    let coord := fun y => ratio (point (ok y) (vals y))
    let lift := fun x : Fin d → ZMod N => x ∘ e.symm ∘ collapseCol ∘ idx
    let sample := univ.map (rank61SingleSample e t)
    let pt := fun y => if ok (lift y) then raw (lift y) else 0
    (∀ (v : ↥recv) x, (sample.filter fun y =>
      ¬ ∀ i, v.val (coord (lift (x+y)) i) ≤ Real.exp (receivingCost p U v.val)).card ≤ c₀) →
    (∀ v ∉ recv, ∀ x, (sample.filter fun y =>
      ¬ ∀ i, v (coord (lift (x+y)) i) ≤ Real.exp (b v)).card ≤ c₁) →
    (∃ arch : InfinitePlace F → (Fin D → ZMod N) → Prop,
      (∀ w x, (sample.filter fun y => ¬ arch w (lift (x+y))).card ≤ c₂) ∧
      ∀ w y, arch w y → ∀ i, ‖w.embedding (coord y i)‖ ≤ Real.exp A) →
    ∀ (H G : ℝ), (∀ v, 0 ≤ b v) → (∀ s, coefficientCost s b (fun _ => 0) ≤ G) →
    (∀ y, jointEnvelope (fun z => ∃ i, coord y i = z) H) →
    ∃ (S : Finset (Fin d → ZMod N)) (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N)) (D₀ : (Fin d → ZMod N) → Ideal (𝓞 F)) (L₀ : Ideal (𝓞 F)),
      S ⊆ sample ∧ S.card = m^2 ∧ (∀ v x, (S.filter fun y => x+y ∈ bad v).card ≤ c) ∧
      (∀ v x, (S.filter fun y => x+y ∈ bad' v).card ≤ c) ∧
      (∀ (v : ↥recv) y, y ∉ bad v.val → ∀ j,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v)) (pt y j)‖ ≤ Real.exp U) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v → ∀ j, v (pt y j) ≤ Real.exp (b v)) ∧
      (∀ (w : InfinitePlace F) y, y ∉ bad' w → ∀ j, ‖w.embedding (pt y j)‖ ≤ Real.exp A) ∧
      (∀ y, D₀ y ≠ ⊥) ∧ L₀ ≠ ⊥ ∧ (∀ y, normalizedLogNorm (D₀ y) ≤ H) ∧
      normalizedLogNorm L₀ ≤ G ∧ (∀ y j, IdealClears (D₀ y) (pt y j)) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v → emultiplicity v.maximalIdeal.asIdeal (D₀ y) ≤
        emultiplicity v.maximalIdeal.asIdeal L₀) ∧
      ∀ y, jointEnvelope (fun z => ∃ j, pt y j = z) H := by
  intro recv coord lift sample pt hr hf ha H G hb cost height
  obtain ⟨S,bad,bad',hsub,hsize,hfin,hinf,hrec,haway,harch⟩ :=
    rank61SingleRawSample (m:=m) idx e t p place ok vals raw sub b U A c₀ c₁ c₂ c q hq hc hc₀ hp ht hr₀ hf₁ ha₂ hr hf ha
  have env (y) : jointEnvelope (K:=F) (fun z => ∃ j, pt y j = z) H := by
    apply Q484.Mixed.jointWithZero (height (lift y))
    rintro _ ⟨j,rfl⟩
    by_cases ho : ok (lift y)
    · right
      simpa only [pt,ho,↓reduceIte,coord] using sub _ ho j
    · left
      simp [pt,ho]
  obtain ⟨D₀,L₀,hD,hL,nD,nL,clear,ord⟩ :=
    chosenLocalIdeals (fun y z => ∃ j, pt y j = z) (fun v y => v ∉ recv ∧ y ∉ bad v)
      H G b hb cost env (by
        rintro v y ⟨hv,hy⟩ _ ⟨j,rfl⟩
        exact haway v hv y hy j)
  exact ⟨S,bad,bad',D₀,L₀,hsub,hsize,hfin,hinf,hrec,haway,harch,hD,hL,nD,nL,
    fun y j => clear y _ ⟨j,rfl⟩,fun v hv y hy => ord v y ⟨hv,hy⟩,env⟩

#print axioms rank61SingleRawIdeals
end Q484.Signed.Direct