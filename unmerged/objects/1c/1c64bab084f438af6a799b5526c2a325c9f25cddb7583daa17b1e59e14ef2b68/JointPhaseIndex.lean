import Q484.CrystalFull.JointPhaseTransfer
import Q484.Smooth.GlobalShiftIdeal
import Q484.Readout.ShiftQ

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.CrystalFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial Q484.Local Q484.Smooth
noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

def jointLabel {n l : ℕ} (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (N : ℕ) [NeZero N] : (Fin l → ZMod N) ≃ FullGrid (Fin n) N :=
  (shiftQ h N).symm.toEquiv

theorem joint_relabel_jet {X I Y F : Type} [DecidableEq I] [DecidableEq X] [Zero F]
    {l : ℕ} (S : Finset (Fin l → ℕ)) (e : Y ≃ X × ↥S)
    (u : X ≃ I) (c : I → (Fin l → ℕ) → F) :
    shiftedJet S (e.trans (Equiv.prodCongr u (Equiv.refl _))) 1 c =
      shiftedJet S e 1 (fun y => c (u y)) := by
  ext i j
  simp [shiftedJet]

theorem joint_disc_index {K F L : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (b : Fin n → ZMod N) (accept : FullGrid (Fin n) N → Prop) (v : Fin n → L)
    (zero : ep 0 = 0)
    (marked : ∀ x, receivingPoints E σ (gridBlock Q label x none) =
      receivingPoints E σ (gridBlock 0 label (discShear b x) none) + ep (((x.1.val : L)/N) • v))
    (add : ∀ a b : Fin n → L, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (ht : ∀ i : Fin N, ‖(i.val : L)/N‖ ≤ 1)
    (hv : ∀ u, ‖v u‖ ≤ δ/2)
    (ry : ∀ y, accept y → ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock 0 label y j)))
    (rx : ∀ x, accept (discShear b x) → ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (gridBlock Q label x j)))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (bits d : ℕ) (prec : ℝ)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ (2 : ℝ)^bits) (hdeg : q.totalDegree ≤ d)
    (A J : ℕ)
    (budget : (bits:ℝ)*Real.log 2 + d*Real.log (max 1 H) + J*Real.log (1/δ) +
      40*prec*Real.log 2 ≤ ((A:ℝ)+1)*Real.log 2)
    (bad : Finset (FullGrid (Fin n) N))
    (hbad : ∀ x, x ∉ bad → accept (discShear b x)) :
    let S := jetIndices l J
    let e := globalJetOrder (Fin l → ZMod N) l J
    let u := jointLabel h N
    let idx := e.trans (Equiv.prodCongr u (Equiv.refl _))
    let a := discLetter h C label (h.symm (.inl ())) (shiftBlock h) D q A J
    let coeff := fun y => letterCoeff q
      (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) D (u y))
    let Z := shiftedJet S e 1 coeff
    let Y := JetIndex l J × (Fin l → ZMod N)
    ∃ R W : Matrix Y Y L,
      ((waveShear (shiftPerm S idx (discShear b)) (shiftedJet S e 1 (fun y => a (u y)))).map
        (MvPolynomial.map σ.toRingHom)).map (eval (discParameter v)) =
        Z.map σ.toRingHom + R + W ∧
      R.rank ≤ bad.card * S.card ∧
      (∀ i j, ‖W i j‖ ≤ (2 : ℝ)^(-40 * prec)) ∧
      ∀ i j, u (e j).1 ∉ bad →
        ‖σ (Z i j)‖ ≤ (2 : ℝ)^bits * (max 1 H)^d / δ^J := by
  intro S e u idx a coeff Z Y
  have hj (j : Fin l → ℕ) (hj : j ∈ S) : (∑ t, j t) ≤ J :=
    ((mem_jetIndices _ _ _).mp hj).le
  have hp : (discShear b).trans ((1 : Equiv.Perm (FullGrid (Fin n) N)).trans
      (discShear b).symm) = 1 := by ext x : 1; simp
  have ht₀ := joint_disc_transfer_budget ctrl hD τ σ h Q label b accept v zero marked add
    ultra hd hd1 ht hv ry rx q bits d prec hq hdeg A J S hj budget 1 bad hbad idx
  dsimp only at ht₀
  rw [hp] at ht₀
  unfold idx at ht₀
  rw [joint_relabel_jet, joint_relabel_jet] at ht₀
  exact ht₀

end
end Q484.CrystalFull
