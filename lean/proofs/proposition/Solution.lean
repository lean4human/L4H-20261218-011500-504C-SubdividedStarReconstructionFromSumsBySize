-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Graph.DaillyReconstruction.SumComposition

open D5.S3.Combinatorics.Graph.DaillyReconstruction

-- Name the two definitions local to the frozen proposition.
private abbrev DaillySizewise.targetSpider (lengths : Fin 3 → ℕ) : SimpleGraph (Vertex lengths) :=
  { Adj := fun u v => match u, v with
      | none, none => False
      | none, some q => q.2.val = 0
      | some p, none => p.2.val = 0
      | some p, some q => p.1 = q.1 ∧
          (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)
    symm := by
      constructor
      intro u v h
      cases u <;> cases v
      · exact h
      · exact h
      · exact h
      · exact ⟨h.1.symm, h.2.symm⟩
    loopless := by
      constructor
      intro u h
      obtain _ | ⟨a, j⟩ := u
      · exact h
      · change a = a ∧ (j.val + 1 = j.val ∨ j.val + 1 = j.val) at h
        omega }

private noncomputable abbrev DaillySizewise.targetSums {V Symbol : Type} [Fintype V]
    (G : SimpleGraph V) (label : V → Symbol) :
    Fin (Fintype.card V) → Symbol → ℕ := by
  classical
  exact fun i symbol =>
    ∑ U ∈ Finset.univ.filter
      (fun U : Finset V => U.card = i.val + 1 ∧ (G.induce (U : Set V)).Connected),
      ∑ v ∈ U, if label v = symbol then 1 else 0

private theorem DaillySizewise.targetSpider_eq (lengths : Fin 3 → ℕ) :
    DaillySizewise.targetSpider lengths = spider lengths := by
  apply SimpleGraph.adj_inj.mp
  funext u v
  cases u <;> cases v <;> rfl

private theorem DaillySizewise.targetSums_eq {V Symbol : Type} [Fintype V]
    (G : SimpleGraph V) (label : V → Symbol) :
    DaillySizewise.targetSums G label = fun i => sumComposition G label (i.val + 1) := rfl

private theorem DaillySizewise.reconstruct {V Symbol : Type} [Fintype V]
    {G H : SimpleGraph V} (sameGraph : G = H)
    (injective : Function.Injective
      (fun label : V → Symbol => fun i : Fin (Fintype.card V) => sumComposition H label (i.val + 1)))
    (label₁ label₂ : V → Symbol)
    (equalSums : DaillySizewise.targetSums G label₁ = DaillySizewise.targetSums G label₂) :
    ∃ e : SimpleGraph.Iso G G, ∀ v, label₁ v = label₂ (e v) := by
  subst H
  rw [DaillySizewise.targetSums_eq, DaillySizewise.targetSums_eq] at equalSums
  have equalLabels : label₁ = label₂ := injective equalSums
  exact ⟨SimpleGraph.Iso.refl (G := G), fun v => congrFun equalLabels v⟩

private def DaillySizewise.Reconstructs (lengths : Fin 3 → ℕ) (q : ℕ) : Prop :=
  ∀ label₁ label₂ : Vertex lengths → Fin q,
    DaillySizewise.targetSums (DaillySizewise.targetSpider lengths) label₁ =
      DaillySizewise.targetSums (DaillySizewise.targetSpider lengths) label₂ →
    ∃ e : SimpleGraph.Iso (DaillySizewise.targetSpider lengths) (DaillySizewise.targetSpider lengths),
      ∀ v, label₁ v = label₂ (e v)

private theorem DaillySizewise.lengths_eq (m : ℕ) :
    daillyLengths m = (![1, 4, 20 * m + 7] : Fin 3 → ℕ) := rfl

private theorem DaillySizewise.dailly (m q : ℕ) : DaillySizewise.Reconstructs ![1, 4, 20 * m + 7] q := by
  have reconstructsUpstream : DaillySizewise.Reconstructs (daillyLengths m) q :=
    DaillySizewise.reconstruct (Symbol := Fin q) (DaillySizewise.targetSpider_eq (daillyLengths m))
      (dailly_sumComposition_injective m (Fin q))
  exact Eq.mp (congrArg (fun lengths => DaillySizewise.Reconstructs lengths q)
      (DaillySizewise.lengths_eq m)) reconstructsUpstream

private theorem DaillySizewise.four_gt_one : 1 < (4 : ℕ) := by decide

private theorem DaillySizewise.longer (bound : ℕ) : bound < 20 * bound + 7 := by omega

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨4, DaillySizewise.four_gt_one, ?_⟩
  intro bound
  refine ⟨20 * bound + 7, DaillySizewise.longer bound, ?_⟩
  intro q _
  exact DaillySizewise.dailly bound q
