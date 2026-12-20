import Q484.HeightFull.MarkedFiniteCombine
import Q484.HeightFull.MarkedOrbitCurveFinite
import Q484.HeightFull.MarkedReceivingCost
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection Real WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2400000
variable {L I : Type} [Field L] [NumberField L] {K : I → Type}
  [LinearOrder I] [Fintype I] [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
open NumberField Q484.Local Q484.Height.MarkedUnit
theorem markedOrbitFiniteCombine (g₂ g₃ : L) (u t : ∀ i, Labels K i → L) :
    ∃ (M₀ : ℕ) (P : ℝ), 0 < M₀ ∧ 0 ≤ P ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
      {N d : ℕ} [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
      {Z E : Type} [AddCommGroup Z] [AddCommGroup E] (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
      (β : killedBy N E ≃+ ZMod N × ZMod N)
      (base : Z →+ (I → E)) (mark : ∀ i, K i → E)
      (aff : E →+ Point ((markedShort g₂ g₃).baseChange F))
      (vec : ZMod N → Z → (Bool → Fin 2 → E) → Idx → F)
      (tor : ZMod N → Z → (Bool → Fin 2 → E) → ∀ i, Labels K i → F)
      (hn : ∀ i j, (2:ℕ) • aff (marks mark i j) ≠ 0)
      (hu : ∀ i j, markedX (aff (marks mark i j)) = algebraMap L F (u i j))
      (ht : ∀ i j, markedY (aff (marks mark i j)) = algebraMap L F (t i j))
      (inj : Function.Injective aff) (aux : ∀ i, K i → Fin 3 → E)
      (M : ℕ) (hM : 0 < M) (recv : Finset (FinitePlace F))
      (bad : FinitePlace F → Finset (Fin d → ZMod N)) (pure : Finset (Fin d → ZMod N))
      (b d₀ r : FinitePlace F → ℝ) (B D R : ℝ)
      (hb : ∀ v, 0 ≤ b v) (cb : ∀ s, coefficientCost s b (fun _ => 0) ≤ B)
      (hd : ∀ v, 0 ≤ d₀ v) (cd : ∀ s, coefficientCost s d₀ (fun _ => 0) ≤ D)
      (hr : ∀ v, 0 ≤ r v) (cr : ∀ s, coefficientCost s r (fun _ => 0) ≤ R),
    let l := fun v : FinitePlace F => log ((v ((M*N:ℕ):F))⁻¹)
    let row := fun y => hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
    let pts := fun y => combined (base (row y).2.1) (row y).2.2
    let coords := gridPhysicalFamily (markedShort g₂ g₃) base mark aff ZMod.val N vec tor
    let pt := orbitProjectiveGrid Q basis β idx 1 (projection base mark coords)
    let x := fun y => ratio (pt (Multiplicative.ofAdd y))
    (∀ v ∈ recv, ∀ y, y ∉ bad v → y ∉ pure → ∀ i, v (x y i) ≤ exp (r v)) →
    (∀ v ∉ recv, ∀ y, y ∉ bad v → y ∉ pure →
      (∀ i, pts y i ≠ 0 ∧ v (markedX (aff (pts y i))) ≤ exp (2*l v)) ∧
      (∀ i j, ∀ w ∈ slopeWindow (mark i j) (aux i j),
        pts y (.inl i) + w ≠ 0 ∧ v (markedX (aff (pts y (.inl i) + w))) ≤ exp (2*l v))) →
    (∀ (v : FinitePlace F) y, Good (pts y) (marks mark) →
      (∀ i, v (markedX (aff (pts y i))) ≤ exp (2*l v)) →
      ∀ i, v (vec (row y).1 (row y).2.1 (row y).2.2 i) ≤ exp (b v)) →
    (∀ v ∉ recv, ∀ y, y ∉ bad v → y ∉ pure → Good (pts y) (marks mark) →
      ∀ i j, let z := tor (row y).1 (row y).2.1 (row y).2.2 i j
             log (max 1 (max (v z) (v (z⁻¹)))) ≤ 66*d₀ v + 14*l v) →
    ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ s, coefficientCost s g (fun _ => 0) ≤ R+B+4*(log M₀+2*log (M*N:ℕ))+P+66*D+15*log (M*N:ℕ)) ∧
      ∀ v y, y ∉ bad v → y ∉ pure → ∀ i, v (x y i) ≤ exp (g v) := by
  obtain ⟨M₀,hM₀,curve⟩ := markedOrbitCurveFinite g₂ g₃ u t
  obtain ⟨P,hP,param⟩ := markedParameterFinite u t
  refine ⟨M₀,P,hM₀,hP,?_⟩
  intro F _ _ _ N d _ idx Z E _ _ Q basis β base mark aff vec tor hn hu ht inj aux M hM recv bad pure b d₀ r B D R hb cb hd cd hr cr l row pts coords pt x hrecv win vecB torB
  have cl (s : Finset (FinitePlace F)) : coefficientCost s (fun v => 2*l v) (fun _ => 0) ≤ 2*log (M*N:ℕ) := by
    have hl : coefficientCost s l (fun _ => 0) ≤ log (M*N:ℕ) := by
      simpa only [coefficientCost,l,log_inv,mul_zero,Finset.sum_const_zero,add_zero] using
        Q484.Height.orbitIntegerCost s (M*N) (mul_ne_zero hM.ne' (NeZero.ne N))
    simp only [two_mul,markedFiniteAdd]
    exact add_le_add hl hl
  obtain ⟨c,hc,cc,hcurve⟩ := curve F _ _ (fun v => mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (Q484.AddChange.integerLog_nonneg (M*N) v)) cl
  obtain ⟨p,hp,cp,par⟩ := param F (markedShort g₂ g₃)
  let a := fun y => coords (row y).1 (row y).2.1 (row y).2.2
  let ok := fun y => Good (pts y) (marks mark)
  have eq : x = fun y => ratio (point (ok y) (a y)) := by
    funext y
    dsimp only [x,pt,orbitProjectiveGrid]
    rw [one_zsmul]
    rfl
  rw [eq] at hrecv ⊢
  refine markedFiniteCombine a ok M N hM (NeZero.pos N) (fun y => (row y).1.val) (fun _ => rfl)
    recv bad pure r b c p d₀ _ _ _ _ _ hr hb hc hp hd cr cb cc cp cd hrecv ?_
  intro v hv y hy hpy good
  obtain ⟨hw,hw'⟩ := win v hv y hy hpy
  refine ⟨vecB v y good (fun i => (hw i).2),
    hcurve idx Q basis β base mark aff vec tor hn hu ht inj aux v y hw hw',?_⟩
  intro i j
  obtain ⟨ha,ha'⟩ := par i j _ (hu i j) (ht i j) v
  exact ⟨gridParameter (markedShort g₂ g₃) (aff (marks mark i j)),
    tor (row y).1 (row y).2.1 (row y).2.2 i j,rfl,ha,ha',torB v hv y hy hpy good i j⟩

#print axioms markedOrbitFiniteCombine
end Q484.HeightFull

