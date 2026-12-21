import JActualAppChainLegs
namespace Q484.Spectral
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]

private theorem factorExplicit29 {S I : Type} [Fintype S] [Fintype I]
    (b d : I → S → Type) [∀ k i, Fintype (d k i)]
    (M : ∀ k i, Matrix (b k i) (d k i) ℂ)
    (T : ∀ k, (∀ i, d k i) → ℂ)
    (F : ∀ i, Fintype (∀ k, d k i)) :
    ∃ X : ∀ i, Matrix (∀ k, b k i) (∀ k, d k i) ℂ,
      siteProduct (fun k => contractSites (M k) (T k)) =
        @contractSites S _ (fun i => ∀ k, b k i) (fun i => ∀ k, d k i) F X (siteProduct T) := by
  let X := fun i => Matrix.of (fun (x : ∀ k, b k i) (y : ∀ k, d k i) =>
    ∏ k, M k i (x k) (y k))
  have eq : ∀ G : ∀ i, Fintype (∀ k, d k i),
      @contractSites S _ (fun i => ∀ k, b k i) (fun i => ∀ k, d k i) G X (siteProduct T) =
      @contractSites S _ (fun i => ∀ k, b k i) (fun i => ∀ k, d k i) F X (siteProduct T) := by
    intro G
    rw [Subsingleton.elim G F]
  exact ⟨X, (contract_factorwise M T).symm.trans (eq _)⟩

private theorem mergeExplicit29 {S : Type} [Fintype S]
    (out mid src : S → Type) [∀ i, Fintype (out i)] [∀ i, Fintype (mid i)]
    [∀ i, Fintype (src i)] (Z : (∀ i, out i) → ℂ) (V : (∀ i, mid i) → ℂ)
    (T : (∀ i, src i) → ℂ)
    (net : ∃ Q : ∀ i, Matrix (out i) (mid i) ℂ, Z = contractSites Q V)
    (leg : ∃ X : ∀ i, Matrix (mid i) (src i) ℂ, V = contractSites X T) :
    ∃ P : ∀ i, Matrix (out i) (src i) ℂ, Z = contractSites P T := by
  obtain ⟨Q,hQ⟩ := net
  obtain ⟨X,hX⟩ := leg
  exact ⟨fun i => Q i * X i, hQ.trans ((congrArg (contractSites Q) hX).trans
    (contractSites_comp Q X T))⟩
 
private theorem attachLegMatrices29 {S K J : Type} [Fintype S] [Fintype K] [Fintype J]
    [DecidableEq K] [DecidableEq J]
    (out mid : S → Type) [∀ i, Fintype (out i)] [∀ i, Fintype (mid i)]
    (leg : J → S → Type) [∀ j i, Fintype (leg j i)]
    (T : ∀ j, (∀ i, leg j i) → ℂ) (V : J → (∀ i, mid i) → ℂ)
    (Z : (∀ i, out i) → ℂ)
    (net : ∃ Q : ∀ i, Matrix (out i) (K × J → mid i) ℂ,
      Z = contractSites Q (siteProduct (d := fun _ => mid) (fun k : K × J => V k.2)))
    (localMap : ∀ j, ∃ X : ∀ i, Matrix (mid i) (leg j i) ℂ,
      V j = contractSites X (T j)) :
    ∃ P : ∀ i, Matrix (out i) (∀ k : K × J, leg k.2 i) ℂ,
      Z = contractSites P (siteProduct (d := fun k : K × J => leg k.2) (fun k => T k.2)) := by
  choose X hX using localMap
  refine mergeExplicit29 out (fun i => K × J → mid i)
    (fun i => ∀ k : K × J, leg k.2 i) Z _ _ net ?_
  have hv : (fun k : K × J => V k.2) =
      (fun k : K × J => contractSites (X k.2) (T k.2)) := funext fun k => hX k.2
  rw [hv]
  exact factorExplicit29 (I := K × J) (fun _ => mid) (fun k => leg k.2)
    (fun k => X k.2) (fun k => T k.2) inferInstance
variable [DecidableEq C] [DecidableEq H]
theorem actualChainMatrices29 (t : ℕ) (hs : 0 < s)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (U : Fin s → Bool → Matrix H H ℂ) (A B : Fin s → Matrix (C × H) (C × H) ℂ)
    (form : ∀ j : Fin s, ∀ w (u v : C × H), M w j.rev.val u v =
      wireEnd u.1 v.1 * U j (decide (w j.rev = 1)) u.2 v.2 +
      (if decide (w j.rev = 1) then A j else B j) u v) :
    ∃ P : ∀ i, Matrix (extendedBasis s d t i)
        (∀ k : Fin t × (Fin s ⊕ Bool), chainLegDim29 hs d C H k.2 i) ℂ,
      extendTensor (chainOutput M R L) = contractSites P
        (siteProduct (d := fun k : Fin t × (Fin s ⊕ Bool) => chainLegDim29 hs d C H k.2)
          (fun k => chainLegTensor29 hs U A B L k.2)) := by
  letI : ∀ i, Fintype (extendedBasis s d t i) := by
    rintro (i | i)
    · exact inferInstanceAs (Fintype (siteBasis s d t i))
    · exact inferInstanceAs (Fintype Unit)
  exact attachLegMatrices29 (K := Fin t) (J := Fin s ⊕ Bool)
    (extendedBasis s d t) (transferInput s d C H) (chainLegDim29 hs d C H)
    (chainLegTensor29 hs U A B L) (chainFactor M R L) (extendTensor (chainOutput M R L))
    (chainNetwork t M R L) (actualChainLegs29 hs M R L U A B form)

#print axioms actualChainMatrices29
end
end Q484.Spectral
