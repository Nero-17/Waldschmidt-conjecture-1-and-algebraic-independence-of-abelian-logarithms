import Q484.JointCrystal.Entry75JinShiftedAtoms
import Q484.JointCrystal.Entry75JinAtomicDeletedTorsion

namespace Q484.HeightGrid
open Q484.Upper Q484.JointCrystal Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open Q484.HeightDisk Q484.Crystal Q484.CrystalFull Q484.Scales Filter Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2200000

section
variable {K I : Type} [NormedField K] [CharZero K] [DecidableEq K] [LinearOrder I] [Fintype I]
    (Ds : Bool → WeierstrassCurve.Affine K) (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
    {N : ℕ} [NeZero N] (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
    (φs : ∀ b, Bs b ≃+ (Ds b).Point) {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) (p : ℕ)

noncomputable def entry75JinAtomicPure (Q : I → Bs true) (y : Multiplicative (Fin d → ZMod N)) :
    CurveBoxBlock I → K :=
  let Y := fun i => curveBoxMarkedPoint (labs true) Q i (y.toAdd (idx.symm .scalar))
      (curveBoxPair idx (.inl i) y.toAdd)
  let marked := fun i => (p:K)^3 * markedX (φs true (Y i))
  let a := fun u b j => (p:K)^3 * markedX (φs b (orbitPurePoint (labs b) u b j))
  Sum.elim marked (Sum.elim (a (y.toAdd ∘ idx.symm) true) (a (y.toAdd ∘ idx.symm) false))

noncomputable def entry75JinAtomicApprox {V : Type} (β : (Ds true).Point → K)
    (g₂ : K) (ix : I → V) (cut : ℕ) (w : Multiplicative (Fin d → ZMod N)) :
    CurveBoxBlock I → MvPolynomial V K :=
  let Z := fun i => curveBoxMarkedPoint (labs true) 0 i (w.toAdd (idx.symm .scalar))
      (curveBoxPair idx (.inl i) w.toAdd)
  let poly := fun i => jetCut (jinMarkedLayer p (markedX (φs true (Z i))) (markedY (φs true (Z i)))
      (β (φs true (Z i))) g₂ (((w.toAdd (idx.symm .scalar)).val:K)/N) (ix i)) cut
  let a := fun u b j => (p:K)^3 * markedX (φs b (orbitPurePoint (labs b) u b j))
  Sum.elim poly (Sum.elim (MvPolynomial.C ∘ a (w.toAdd ∘ idx.symm) true)
    (MvPolynomial.C ∘ a (w.toAdd ∘ idx.symm) false))
end

theorem entry75JinShiftedDeleted {I : Type} [LinearOrder I] [Fintype I]
    {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
    let N := m^k
    let R := smoothR m
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [NeZero N] {W U K V : Type} [NormedField K] [CharZero K] [DecidableEq K]
      (Ds : Bool → WeierstrassCurve.Affine K) (Bs : Bool → Type) [∀ b, AddCommGroup (Bs b)]
      (labs : ∀ b, killedBy N (Bs b) ≃+ ZMod N × ZMod N)
      (φs : ∀ b, Bs b ≃+ (Ds b).Point) (p : ℕ) (Q poles : I → Bs true)
      (β : (Ds true).Point → K) (g₂ : K) (ix : I → V) (cut : ℕ)
      {L : W → Type} [∀ v, NormedField (L v)]
      (g : ∀ v, K →+* L v) (pt : ∀ v, V → L v)
      (shift : W → Equiv.Perm G),
      let pure := entry75JinAtomicPure Ds Bs labs φs idx p Q
      let approx := entry75JinAtomicApprox Ds Bs labs φs idx p β g₂ ix cut
      let δ := (((p:ℝ)^2)⁻¹)^(cut+1)
      (∀ v (y : G), curveBoxPointKeep idx (labs false) (labs true) Q poles y.toAdd →
        curveBoxPointKeep idx (labs false) (labs true) 0 0 (shift v y).toAdd →
        ∀ w, localPair 1 δ (g v (pure y w))
          (MvPolynomial.eval (pt v) (MvPolynomial.map (g v) (approx (shift v y) w)))) →
      ∃ except : W → U → Finset G,
        (∀ v u y, y ∉ except v u → ∀ w, localPair 1 δ (g v (pure y w))
          (MvPolynomial.eval (pt v) (MvPolynomial.map (g v) (approx (shift v y) w)))) ∧
        ∀ J : ℕ,
        let deleted := Fintype.card (JetIndex d J) * (Fintype.card G / ⌊R⌋₊^40)
        (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) ∧
        (deleted:ℝ) * R^31 ≤ Fintype.card (JetIndex d J × G) := by
  filter_upwards [entry75JinAtomicDeletedTorsion idx 0] with m run
  intro k hk N R G _ W U K V _ _ _ Ds Bs _ labs φs p Q poles β g₂ ix cut L _ g pt shift pure approx δ h
  obtain ⟨except,keep,size⟩ := run k hk (U:=U) Multiplicative.toAdd shift (labs false)
    (labs true) Q poles (fun _ _ _ _ => ∅) (by simp)
  exact ⟨except,fun v u y hy => h v y (keep v u y hy).1 (keep v u y hy).2.1,size⟩

#print axioms entry75JinShiftedDeleted
end Q484.HeightGrid

