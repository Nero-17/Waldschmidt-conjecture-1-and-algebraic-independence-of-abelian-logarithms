import Q484.HeightComplex.PoleRootBasisKer
import Q484.HeightFull.GridRootGlobal
namespace Q484.JointCrystal
open Q484.Height Q484.Height.ComplexFactor Q484.Height.MarkedProjection Q484.Crystal
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
variable {I E H A L C : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup H]
    [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup C]
    {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
theorem chainDoubleRoots (N : ℕ) [NeZero N] (D : PointBiextension A L)
    (V : D.Coordinates ι u Λ η) (φ : H →+ A) (π : I → E →+ H)
    (mark : ∀ i : I, upperMarks i → H)
    (lift : ∀ i j, E →+ D.H (φ (mark i j)))
    (liftProj : ∀ i j x, D.π (φ (mark i j)) (lift i j x) = φ (π i x))
    (ker : ∀ x, (∀ i, π i x = 0) → (∀ i j, lift i j x = 0) →
      ∃! y, (∀ i, π i y = 0) ∧ (∀ i j, lift i j y = 0) ∧ N • y = x)
    (sur : ∀ (a : I → H) (b : ∀ i j, D.H (φ (mark i j))),
      (∀ i j, D.π (φ (mark i j)) (b i j) = φ (a i)) →
      ∃ x, (∀ i, π i x = a i) ∧ ∀ i j, lift i j x = b i j)
    (β : killedBy N H ≃+ ZMod N × ZMod N) (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (hβ : ∀ v : ℤ × ℤ, ι (φ (β.symm (v.1,v.2)).val) = u (Λ v / N))
    (hroot : algebraMap L ℂ ((root 1).val.toMul : L) = Complex.exp (2 * Real.pi * Complex.I / N))
    (old : killedBy N E ≃+ TorsionCoords I N)
    (row : ∀ x i, π i x.val = (β.symm ((old x).1 i)).val)
    (col : ∀ x, (old x).1 = 0 → ∀ i j, lift i j x.val =
      D.j (φ (mark i j)) (root ((old x).2 ⟨(i,j.val),j.property⟩)).val)
    (P Q : E) (hQ : N • Q = P) (z t : I → ℂ) (γ : PairIndex I → ℂ)
    (q w : ∀ i, upperMarks i → ℂ) (a : ∀ i, upperMarks i → A)
    (hp : ∀ i j, ι (φ (mark i j)) = u (q i j))
    (hq : ∀ i, ι (φ (π i Q)) = u (z i / N))
    (ha : ∀ i j, N • a i j = φ (mark i j)) (hw : ∀ i j, ι (a i j) = u (w i j))
    (hn : ∀ i j, q i j = N • w i j)
    (base : ∀ i j, V.value (φ (mark i j)) (lift i j P) (z i) (q i j) =
      Complex.exp (centerExtend γ (.inl i) j - t i * q i j)) :
    ∃ (Q' : E) (basis : killedBy N E ≃+ TorsionCoords I N),
      N • Q' = P ∧ (∀ i, π i Q' = π i Q) ∧
      (∀ x, (basis x).1 = (old x).1) ∧
      (∀ x, (old x).1 = 0 → basis x = old x) ∧
      (∀ i j (x : TorsionCoords I N) (v : ℤ × ℤ), ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
        V.value (φ (mark i j)) (lift i j (basis.symm x).val) (Λ v / N) (q i j) =
        Complex.exp (-(η v * w i j) + ((x.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
          (2 * Real.pi * Complex.I / N))) ∧
      ∀ i j, V.value (φ (mark i j)) (lift i j Q') (z i / N) (q i j) =
        Complex.exp (centerExtend γ (.inl i) j / N - t i / N * q i j) := by
  let j (l : PairIndex I) : upperMarks l.val.1 := ⟨l.val.2,l.property⟩
  let pts := fun l : PairIndex I => φ (mark l.val.1 (j l))
  let lifts := fun l : PairIndex I => lift l.val.1 (j l)
  obtain ⟨injT,surT⟩ := gridRootTorsionLift N D pts φ π lifts (by
    intro x hx ht
    obtain ⟨y,⟨hy,hy',he⟩,hu⟩ := ker x hx (fun i l => ht ⟨(i,l.val),l.property⟩)
    exact ⟨y,⟨hy,fun l => hy' _ (j l),he⟩,
      fun z hz => hu z ⟨hz.1,fun i l => hz.2.1 ⟨(i,l.val),l.property⟩,hz.2.2⟩⟩) (by
    intro a b h
    obtain ⟨x,hx,hy⟩ := sur a (fun i l => b ⟨(i,l.val),l.property⟩)
      (fun i l => h ⟨(i,l.val),l.property⟩)
    exact ⟨x,hx,fun l => hy _ (j l)⟩)
  obtain ⟨basis,rows,cols,center⟩ := hpRootBasisKer N D pts φ π lifts (fun l => liftProj _ (j l))
    injT (fun a b ha hb h => surT a b h ha hb) β root V hβ hroot
    (fun l => a _ (j l)) (fun l => w _ (j l)) (fun l => q _ (j l))
    (fun l => ha _ (j l)) (fun l => hw _ (j l)) (fun l => hn _ (j l))
  have hr : IsPrimitiveRoot ((root 1).val.toMul : L) N := by
    apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap L ℂ) _ (algebraMap L ℂ).injective
    rw [hroot]
    exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  obtain ⟨Q',div,proj,init⟩ := gridRootGlobal V N _ hr pts φ π lifts (fun l => liftProj _ (j l))
    surT Q P hQ z t (fun l => q _ (j l)) γ (fun l => hp _ (j l)) hq (fun l => base _ (j l))
  have first (x : killedBy N E) : (basis x).1 = (old x).1 := by
    funext i
    apply β.symm.injective
    apply Subtype.ext
    have h := rows (basis x) i
    rw [basis.symm_apply_apply] at h
    exact h.symm.trans (row x i)
  refine ⟨Q',basis,div,proj,first,?_,fun i l x => center x ⟨(i,l.val),l.property⟩,init⟩
  intro x hx
  apply Prod.ext (first x)
  funext l
  apply root.injective
  apply Subtype.ext
  apply D.j_injective (pts l)
  exact (cols x ((first x).trans hx) l).symm.trans (col x hx _ (j l))

#print axioms chainDoubleRoots
end Q484.JointCrystal

