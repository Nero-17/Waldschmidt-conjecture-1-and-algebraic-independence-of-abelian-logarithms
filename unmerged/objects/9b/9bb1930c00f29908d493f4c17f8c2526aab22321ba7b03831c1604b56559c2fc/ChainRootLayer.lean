import Q484.SingleCrystal.ChainDoubleRoots
namespace Q484.JointCrystal
open Q484.Height Q484.Height.ComplexFactor Q484.Height.MarkedProjection Q484.Crystal
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

variable {I E H : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup H]
inductive ChainRootLayer (N : ℕ) [NeZero N] (β : killedBy N H ≃+ ZMod N × ZMod N)
    (old : killedBy N E ≃+ TorsionCoords I N) (P : E) :
    E → (∀ x : E, N • x = P → (killedBy N E ≃+ TorsionCoords I N) → Prop) → Prop where
  | mk {Q : E} {good : ∀ x : E, N • x = P → (killedBy N E ≃+ TorsionCoords I N) → Prop} {A L C : Type} [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup C]
    {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
    (D : PointBiextension A L)
    (V : D.Coordinates ι u Λ η) (φ : H →+ A) (π : I → E →+ H)
    (mark : ∀ i : I, upperMarks i → H)
    (lift : ∀ i j, E →+ D.H (φ (mark i j)))
    (liftProj : ∀ i j x, D.π (φ (mark i j)) (lift i j x) = φ (π i x))
    (ker : ∀ x, (∀ i, π i x = 0) → (∀ i j, lift i j x = 0) →
      ∃! y, (∀ i, π i y = 0) ∧ (∀ i j, lift i j y = 0) ∧ N • y = x)
    (sur : ∀ (a : I → H) (b : ∀ i j, D.H (φ (mark i j))),
      (∀ i j, D.π (φ (mark i j)) (b i j) = φ (a i)) →
      ∃ x, (∀ i, π i x = a i) ∧ ∀ i j, lift i j x = b i j)
     (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (hβ : ∀ v : ℤ × ℤ, ι (φ (β.symm (v.1,v.2)).val) = u (Λ v / N))
    (hroot : algebraMap L ℂ ((root 1).val.toMul : L) = Complex.exp (2 * Real.pi * Complex.I / N))
    
    (row : ∀ x i, π i x.val = (β.symm ((old x).1 i)).val)
    (col : ∀ x, (old x).1 = 0 → ∀ i j, lift i j x.val =
      D.j (φ (mark i j)) (root ((old x).2 ⟨(i,j.val),j.property⟩)).val)
      (z t : I → ℂ) (γ : PairIndex I → ℂ)
    (q w : ∀ i, upperMarks i → ℂ) (a : ∀ i, upperMarks i → A)
    (hp : ∀ i j, ι (φ (mark i j)) = u (q i j))
    (hq : ∀ i, ι (φ (π i Q)) = u (z i / N))
    (ha : ∀ i j, N • a i j = φ (mark i j)) (hw : ∀ i j, ι (a i j) = u (w i j))
    (hn : ∀ i j, q i j = N • w i j)
    (base : ∀ i j, V.value (φ (mark i j)) (lift i j P) (z i) (q i j) =
      Complex.exp (centerExtend γ (.inl i) j - t i * q i j))
    (nextStep : ∀ (Q' : E) (basis : killedBy N E ≃+ TorsionCoords I N) (div : N • Q' = P),
      (∀ i, π i Q' = π i Q) → (∀ x, (basis x).1 = (old x).1) →
      (∀ x, (old x).1 = 0 → basis x = old x) →
      (∀ i j (x : TorsionCoords I N) (v : ℤ × ℤ), ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
        V.value (φ (mark i j)) (lift i j (basis.symm x).val) (Λ v / N) (q i j) =
        Complex.exp (-(η v * w i j) + ((x.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
          (2 * Real.pi * Complex.I / N))) →
      (∀ i j, V.value (φ (mark i j)) (lift i j Q') (z i / N) (q i j) =
        Complex.exp (centerExtend γ (.inl i) j / N - t i / N * q i j)) → good Q' div basis) : ChainRootLayer N β old P Q good

  | of_seed {Q : E} {good : ∀ x : E, N • x = P → (killedBy N E ≃+ TorsionCoords I N) → Prop} (seed : E) (div : N • seed = P) (data : ChainRootLayer N β old P seed good) :
      ChainRootLayer N β old P Q good

theorem chainRootChoose (N : ℕ) [NeZero N] (β : killedBy N H ≃+ ZMod N × ZMod N)
    (old : killedBy N E ≃+ TorsionCoords I N) (P Q : E)
    (good : ∀ x : E, N • x = P → (killedBy N E ≃+ TorsionCoords I N) → Prop)
    (hQ : N • Q = P) (data : ChainRootLayer N β old P Q good) :
    ∃ (x : E) (c : killedBy N E ≃+ TorsionCoords I N) (h : N • x = P),
      (∀ z, (c z).1 = (old z).1) ∧ (∀ z, (old z).1 = 0 → c z = old z) ∧ good x h c := by
  induction data with
  | of_seed seed div _ ih => exact ih div
  | mk D V φ π mark lift liftProj ker sur root hβ hroot row col z t γ q w a hp hq ha hw hn base nextStep =>
    obtain ⟨x,c,h,proj,rows,cols,center,init⟩ := chainDoubleRoots N D V φ π mark lift liftProj ker sur β root
      hβ hroot old row col P _ hQ z t γ q w a hp hq ha hw hn base
    exact ⟨x,c,h,rows,cols,nextStep x c h proj rows cols center init⟩

#print axioms chainRootChoose
end Q484.JointCrystal
