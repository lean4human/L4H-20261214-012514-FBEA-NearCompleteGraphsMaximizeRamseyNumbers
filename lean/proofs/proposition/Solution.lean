import Target

open private containsGraphEdges twoColorRamseyNumber nearCompleteAdj from Target

private def pathMap (center left right : Fin 3) : Option (Fin 2) → Fin 3
  | none => left
  | some k => if k = 0 then center else right

private theorem pathMap_injective (center left right : Fin 3)
    (hcl : center ≠ left) (hcr : center ≠ right) (hlr : left ≠ right) :
    Function.Injective (pathMap center left right) := by
  revert center left right
  decide +kernel

private theorem contains_path {C : SimpleGraph (Fin 3)} {center left right : Fin 3}
    (hcl : center ≠ left) (hcr : center ≠ right) (hlr : left ≠ right)
    (hcLeft : C.Adj center left) (hcRight : C.Adj center right) :
    containsGraphEdges (nearCompleteAdj 2 1) C := by
  refine ⟨⟨pathMap center left right, pathMap_injective _ _ _ hcl hcr hlr⟩, ?_⟩
  intro u v hav
  cases u <;> cases v
  · contradiction
  · rename_i v
    fin_cases v
    · exact hcLeft.symm
    · exact (by contradiction)
  · rename_i u
    fin_cases u
    · exact hcLeft
    · exact (by contradiction)
  · rename_i u v
    fin_cases u <;> fin_cases v
    · exact (hav rfl).elim
    · exact hcRight
    · exact hcRight.symm
    · exact (hav rfl).elim

private theorem path_ramsey_le_three : twoColorRamseyNumber (nearCompleteAdj 2 1) ≤ 3 := by
  apply Nat.sInf_le
  refine ⟨by decide, fun C => ?_⟩
  classical
  by_cases h01 : C.Adj (0 : Fin 3) 1
  · by_cases h02 : C.Adj (0 : Fin 3) 2
    · exact Or.inl (contains_path (by decide) (by decide) (by decide) h01 h02)
    · by_cases h12 : C.Adj (1 : Fin 3) 2
      · exact Or.inl (contains_path (by decide) (by decide) (by decide) h01.symm h12)
      · exact Or.inr (contains_path (by decide) (by decide) (by decide)
          ((C.compl_adj _ _).2 ⟨by decide, fun h => h02 h.symm⟩)
          ((C.compl_adj _ _).2 ⟨by decide, fun h => h12 h.symm⟩))
  · by_cases h02 : C.Adj (0 : Fin 3) 2
    · by_cases h12 : C.Adj (1 : Fin 3) 2
      · exact Or.inl (contains_path (by decide) (by decide) (by decide) h02.symm h12.symm)
      · exact Or.inr (contains_path (by decide) (by decide) (by decide)
          ((C.compl_adj _ _).2 ⟨by decide, fun h => h01 h.symm⟩)
          ((C.compl_adj _ _).2 ⟨by decide, h12⟩))
    · exact Or.inr (contains_path (by decide) (by decide) (by decide)
        ((C.compl_adj _ _).2 ⟨by decide, h01⟩) ((C.compl_adj _ _).2 ⟨by decide, h02⟩))

private def matching : SimpleGraph (Fin 4) where
  Adj u v := u.val / 2 = v.val / 2 ∧ u ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private instance matchingDecidableAdj : DecidableRel matching.Adj := fun u v =>
  inferInstanceAs (Decidable (u.val / 2 = v.val / 2 ∧ u ≠ v))

private theorem matching_two_edges : matching.edgeSet.ncard = 2 := by
  have edgeEq : matching.edgeSet =
      ({s((0 : Fin 4), 1), s((2 : Fin 4), 3)} : Set (Sym2 (Fin 4))) := by
    ext z
    refine Sym2.inductionOn z fun u v => ?_
    rw [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases u <;> fin_cases v <;> decide +kernel
  rw [edgeEq]
  exact Set.ncard_pair (by decide)

private theorem matching_no_isolated (u : Fin 4) : ∃ v, matching.Adj u v := by
  revert u
  decide +kernel

private def leftEndpoint (a : Fin 3) : Fin 6 := ⟨2 * a.val, by omega⟩
private def rightEndpoint (a : Fin 3) : Fin 6 := ⟨2 * a.val + 1, by omega⟩

private def matchingMap (a b : Fin 3) : Fin 4 → Fin 6 :=
  ![leftEndpoint a, rightEndpoint a, leftEndpoint b, rightEndpoint b]

private theorem matchingMap_injective (a b : Fin 3) (hab : a ≠ b) :
    Function.Injective (matchingMap a b) := by
  revert a b
  decide +kernel

private theorem contains_matching {D : SimpleGraph (Fin 6)} {a b : Fin 3}
    (hab : a ≠ b) (ha : D.Adj (leftEndpoint a) (rightEndpoint a))
    (hb : D.Adj (leftEndpoint b) (rightEndpoint b)) :
    containsGraphEdges matching.Adj D := by
  refine ⟨⟨matchingMap a b, matchingMap_injective a b hab⟩, ?_⟩
  intro u v h
  have pairs : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
    revert u v
    decide +kernel
  rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha
  · exact ha.symm
  · exact hb
  · exact hb.symm

private theorem matching_ramsey_ge_four : 4 ≤ twoColorRamseyNumber matching.Adj := by
  have existsSize : {N : ℕ | 0 < N ∧ ∀ C : SimpleGraph (Fin N),
    containsGraphEdges matching.Adj C ∨ containsGraphEdges matching.Adj Cᶜ}.Nonempty := by
    refine ⟨6, by decide, fun C => ?_⟩
    classical
    have ex (a : Fin 3) (ha : ¬ C.Adj (leftEndpoint a) (rightEndpoint a)) :
        Cᶜ.Adj (leftEndpoint a) (rightEndpoint a) := by
      apply (C.compl_adj _ _).mpr
      refine ⟨fun heq => ?_, ha⟩
      have hval := congrArg Fin.val heq
      change 2 * a.val = 2 * a.val + 1 at hval
      omega
    by_cases ha : C.Adj (leftEndpoint 0) (rightEndpoint 0)
    · by_cases hb : C.Adj (leftEndpoint 1) (rightEndpoint 1)
      · exact Or.inl (contains_matching (by decide) ha hb)
      · by_cases hc : C.Adj (leftEndpoint 2) (rightEndpoint 2)
        · exact Or.inl (contains_matching (by decide) ha hc)
        · exact Or.inr (contains_matching (by decide) (ex 1 hb) (ex 2 hc))
    · by_cases hb : C.Adj (leftEndpoint 1) (rightEndpoint 1)
      · by_cases hc : C.Adj (leftEndpoint 2) (rightEndpoint 2)
        · exact Or.inl (contains_matching (by decide) hb hc)
        · exact Or.inr (contains_matching (by decide) (ex 0 ha) (ex 2 hc))
      · exact Or.inr (contains_matching (by decide) (ex 0 ha) (ex 1 hb))
  apply le_csInf existsSize
  intro N hN
  obtain ⟨f, _⟩ | ⟨f, _⟩ := hN.2 (⊥ : SimpleGraph (Fin N))
  · simpa using Fintype.card_le_of_injective f f.injective
  · simpa using Fintype.card_le_of_injective f f.injective

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  have bound := claim 2 2 1 4 (by decide) (by decide) matching
    matching_no_isolated matching_two_edges
  have pathBound := path_ramsey_le_three
  have matchingBound := matching_ramsey_ge_four
  omega
