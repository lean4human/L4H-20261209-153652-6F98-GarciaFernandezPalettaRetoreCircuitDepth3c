import Target

open scoped List

private def depth3cBond (j : ℕ) : Finset ℕ := {j, j + 1}

private def depth3cRunsNat (gates : List (Finset ℕ)) (layers : ℕ) : Prop :=
  ∃ layer : ℕ → ℕ,
    (∀ i < gates.length, layer i < layers) ∧
    ∀ j < gates.length, ∀ i < j,
      (gates.getD i ∅ ∩ gates.getD j ∅).Nonempty → layer i < layer j

private theorem depth3c_runsNat_iff (gates : List (Finset ℕ)) (d : ℕ) :
    depth3cRunsNat gates d ↔ depth3cSchedulable gates d := by
  constructor
  · rintro ⟨layer, hbound, horder⟩
    refine ⟨fun i => ⟨layer i.val, hbound _ i.isLt⟩, ?_⟩
    rintro i j hij ⟨x, hxi, hxj⟩
    apply horder _ j.isLt _ hij
    rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
    exact ⟨x, Finset.mem_inter.mpr ⟨hxi, hxj⟩⟩
  · rintro ⟨layer, horder⟩
    let lay (i : ℕ) := if hi : i < gates.length then (layer ⟨i, hi⟩).val else 0
    refine ⟨lay, ?_, ?_⟩
    · intro i hi
      simp [lay, hi]
    · intro j hj i hij h
      have hi := hij.trans hj
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
      obtain ⟨x, hx⟩ := h
      have hs := Finset.mem_inter.mp hx
      have ho := horder ⟨i, hi⟩ ⟨j, hj⟩ hij ⟨x, hs.1, hs.2⟩
      simpa [lay, hi, hj] using ho

private def depth3cSupportModel (N : ℕ) (P R : Finset ℕ) : List (Finset ℕ) :=
  let bonds := List.range' 1 (N - 1)
  let first := (bonds.filter fun j => j ∉ P).reverse.map depth3cBond
  let second := (bonds.filter fun j => j ∈ P ∨ j ∈ R).map depth3cBond
  let middle := first ++ [{1}] ++ second
  if N ∈ P then middle ++ [{N}] else [{N}] ++ middle

private theorem depth3c_support_eq (N : ℕ) (p : ℕ → Depth3cInhomogeneity)
    (hN : 1 ≤ N) (hterminal : p N ≠ .rho) :
    depth3cCircuit N p = depth3cSupportModel N
      ((Finset.Icc 1 N).filter (fun i => p i = .plus))
      ((Finset.Icc 1 N).filter (fun i => p i = .rho)) := by
  let bonds := List.range' 1 (N - 1)
  let P := (Finset.Icc 1 N).filter (fun i => p i = .plus)
  let R := (Finset.Icc 1 N).filter (fun i => p i = .rho)
  have hbonds : (List.range (N - 1)).map Nat.succ = bonds := by
    simp [bonds, List.range'_eq_map_range, Nat.add_comm]
  have hinside (j : ℕ) (hj : j ∈ bonds) : j ∈ Finset.Icc 1 N := by
    have h := List.mem_range'_1.mp hj
    exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
  have hd : (bonds.filter (fun i => decide (p i ≠ .plus))) = bonds.filter (fun i => decide (i ∉ P)) := by
    apply List.filter_congr
    intro j hj
    simp [P, hinside j hj]
  have ha : (bonds.filter (fun i => decide (p i ≠ .minus))) =
      bonds.filter (fun i => decide (i ∈ P ∨ i ∈ R)) := by
    apply List.filter_congr
    intro j hj
    cases h : p j <;> simp [P, R, hinside j hj, h]
  have hNP (hN : 1 ≤ N) : N ∈ P ↔ p N = .plus := by simp [P, hN]
  simp only [depth3cCircuit, depth3cSupportModel, hbonds, List.filter_reverse]
  change (if p N = .minus then _ else _) = (if N ∈ P then _ else _)
  rw [hd, ha]
  by_cases hm : p N = .minus
  · have hnot : N ∉ P := by
      intro h
      have hp := (hNP hN).mp h
      rw [hm] at hp
      exact Depth3cInhomogeneity.noConfusion hp
    rw [ite_eq_left hm, ite_eq_right hnot]
    simp only [List.append_assoc]
    rfl
  · have hp : p N = .plus := by cases h : p N <;> simp_all
    rw [ite_eq_right hm, ite_eq_left ((hNP hN).mpr hp)]
    rfl

private theorem depth3c_bond_overlap (a b : ℕ)
    (h : (depth3cBond a ∩ depth3cBond b).Nonempty) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  rcases h with ⟨x, hx⟩
  simp [depth3cBond] at hx
  omega

private theorem depth3c_point_overlap {a b : ℕ}
    (h : (({a} : Finset ℕ) ∩ depth3cBond b).Nonempty) : a = b ∨ a = b + 1 := by
  rcases h with ⟨x, hx⟩
  have h := Finset.mem_inter.mp hx
  have hx' := Finset.mem_singleton.mp h.1
  simpa [depth3cBond, hx'] using h.2

private theorem depth3c_overlap_symm {a b : Finset ℕ} (h : (a ∩ b).Nonempty) :
    (b ∩ a).Nonempty := by simpa [Finset.inter_comm] using h

private theorem depth3c_neighbor_overlap (j : ℕ) :
    (depth3cBond j ∩ depth3cBond (j + 1)).Nonempty := by
  exact ⟨j + 1, by simp [depth3cBond]⟩

private theorem depth3c_sublist_pair {l : List ℕ} (hs : l.Pairwise (· < ·))
    {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) : [a,b] <+ l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    have hs' := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' := (List.mem_cons.mp hb).resolve_left (Nat.ne_of_gt hab)
      exact (List.singleton_sublist.mpr hb').cons_cons _
    · have hb' := (List.mem_cons.mp hb).resolve_left (by
        intro he
        subst b
        exact (Nat.not_lt_of_ge (Nat.le_of_lt (hs'.1 a ha'))) hab)
      exact (ih hs'.2 ha' hb').cons _

private theorem depth3c_sublist_triple {l : List ℕ} (hs : l.Pairwise (· < ·))
    {a b c : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a < b) (hbc : b < c) :
    [a,b,c] <+ l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    have hs' := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' := (List.mem_cons.mp hb).resolve_left (Nat.ne_of_gt hab)
      have hc' := (List.mem_cons.mp hc).resolve_left (Nat.ne_of_gt (hab.trans hbc))
      exact (depth3c_sublist_pair hs'.2 hb' hc' hbc).cons_cons _
    · have hxa := hs'.1 a ha'
      have hb' := (List.mem_cons.mp hb).resolve_left (Nat.ne_of_gt (hxa.trans hab))
      have hc' := (List.mem_cons.mp hc).resolve_left (Nat.ne_of_gt (hxa.trans (hab.trans hbc)))
      exact (ih hs'.2 ha' hb' hc').cons _

private theorem depth3c_four_layers {gates : List (Finset ℕ)} {layers : ℕ}
    (hr : depth3cRunsNat gates layers)
    {a b c d : Finset ℕ} (hsub : [a,b,c,d] <+ gates)
    (hab : (a ∩ b).Nonempty) (hbc : (b ∩ c).Nonempty) (hcd : (c ∩ d).Nonempty) :
    4 ≤ layers := by
  obtain ⟨layer, hbound, horder⟩ := hr
  obtain ⟨idx, hmap, hsorted⟩ := List.sublist_eq_map_getElem hsub
  have hlen : idx.length = 4 := by
    simpa using (congrArg List.length hmap).symm
  let i (k : Fin 4) := idx[k.val]'(by omega)
  have hlt (j k : Fin 4) (hjk : j < k) : (i j).val < (i k).val :=
    hsorted.rel_getElem_of_lt (by omega) (by omega) hjk
  have hget (k : Fin 4) : gates.getD (i k).val ∅ = [a,b,c,d].getD k.val ∅ := by
    have e := congrArg (fun l : List (Finset ℕ) => l.getD k.val ∅) hmap.symm
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, i, hlen] using e
  have h01 := horder (i 1).val (i 1).isLt (i 0).val (hlt 0 1 (by decide)) (by
    rw [hget 0, hget 1]
    exact hab)
  have h12 := horder (i 2).val (i 2).isLt (i 1).val (hlt 1 2 (by decide)) (by
    rw [hget 1, hget 2]
    exact hbc)
  have h23 := horder (i 3).val (i 3).isLt (i 2).val (hlt 2 3 (by decide)) (by
    rw [hget 2, hget 3]
    exact hcd)
  have hend := hbound (i 3).val (i 3).isLt
  omega

private theorem depth3c_lower (N : ℕ) (hN : 3 ≤ N) (M R : Finset ℕ) {layers : ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hd : Disjoint M R) (hRpos : R.Nonempty)
    (hfit : depth3cRunsNat (depth3cSupportModel N M R) layers) : 4 ≤ layers := by
  obtain ⟨j, hj⟩ := hRpos
  have hJR := Finset.mem_Icc.mp (hR hj)
  have hjM : j ∉ M := fun h => (Finset.disjoint_left.mp hd) h hj
  let bonds := List.range' 1 (N - 1)
  let D := bonds.filter fun x => x ∉ M
  let A := bonds.filter fun x => x ∈ M ∨ x ∈ R
  let desc := D.reverse.map depth3cBond
  let asc := A.map depth3cBond
  let left : List (Finset ℕ) := [{1}]
  let right : List (Finset ℕ) := [{N}]
  let middle := desc ++ left ++ asc
  have hbond (x : ℕ) (hxl : 1 ≤ x) (hxh : x < N) : x ∈ bonds := by
    simp [bonds, List.mem_range'_1]
    omega
  have jd (x : ℕ) (hl : 1 ≤ x) (hu : x < N) (hm : x ∉ M) : x ∈ D := by
    simp [D, hbond x hl hu, hm]
  have ja (x : ℕ) (hl : 1 ≤ x) (hu : x < N) (hm : x ∈ M ∨ x ∈ R) : x ∈ A := by
    simp [A, hbond x hl hu, hm]
  have ds : D.Pairwise (· < ·) := List.Pairwise.filter _ (List.pairwise_lt_range' 1)
  have asorted : A.Pairwise (· < ·) := List.Pairwise.filter _ (List.pairwise_lt_range' 1)
  have hjd := jd j hJR.1 (by omega) hjM
  have hja := ja j hJR.1 (by omega) (Or.inr hj)
  have sdj : [depth3cBond j] <+ desc :=
    (List.singleton_sublist.mpr (List.mem_reverse.mpr hjd)).map _
  have saj : [depth3cBond j] <+ asc := (List.singleton_sublist.mpr hja).map _
  let L : Finset ℕ := if j = 1 then {1} else depth3cBond (j - 1)
  have hleft : (depth3cBond j ∩ L).Nonempty := by
    by_cases he : j = 1
    · exact ⟨1, by simp [L, he, depth3cBond]⟩
    · have hsub : j - 1 + 1 = j := by omega
      simpa [L, he, hsub] using depth3c_overlap_symm (depth3c_neighbor_overlap (j - 1))
  have trip : [depth3cBond j, L, depth3cBond j] <+ middle := by
    by_cases he : j = 1
    · simpa [middle, L, he, left, desc, asc] using (sdj.append (List.Sublist.refl left)).append saj
    · have hl : 1 ≤ j - 1 := by omega
      by_cases hm : j - 1 ∈ M
      · have sa := (depth3c_sublist_pair asorted (ja (j - 1) hl (by omega) (Or.inl hm))
          hja (by omega)).map depth3cBond
        simpa [middle, L, he, desc, asc] using (sdj.append (List.nil_sublist left)).append sa
      · have sd := (depth3c_sublist_pair ds (jd (j - 1) hl (by omega) hm) hjd (by omega)).reverse.map
          depth3cBond
        simpa [middle, L, he, desc, asc] using (sd.append (List.nil_sublist left)).append saj
  by_cases htop : j + 1 = N
  · have hright : (({N} : Finset ℕ) ∩ depth3cBond j).Nonempty :=
      ⟨N, by simp [depth3cBond, htop]⟩
    by_cases hnM : N ∈ M
    · apply depth3c_four_layers hfit _ hleft (depth3c_overlap_symm hleft) (depth3c_overlap_symm hright)
      simpa [depth3cSupportModel, hnM, middle, desc, asc, D, A, bonds, left, right] using
        trip.append (List.Sublist.refl right)
    · apply depth3c_four_layers hfit _ hright hleft (depth3c_overlap_symm hleft)
      simpa [depth3cSupportModel, hnM, middle, desc, asc, D, A, bonds, left, right] using
        (List.Sublist.refl right).append trip
  · have hlt : j + 1 < N := by omega
    have hright := depth3c_neighbor_overlap j
    by_cases hrM : j + 1 ∈ M
    · have sa := (depth3c_sublist_pair asorted hja
         (ja (j + 1) (by omega) hlt (Or.inl hrM)) (by omega)).map depth3cBond
      have four : [depth3cBond j, L, depth3cBond j, depth3cBond (j + 1)] <+ middle := by
        by_cases h₀ : j = 1
        · simpa [middle, L, h₀, left, desc, asc] using (sdj.append (List.Sublist.refl left)).append sa
        · by_cases hm : j - 1 ∈ M
          · have sa' : [j - 1, j, j + 1] <+ A := by
              exact depth3c_sublist_triple asorted (ja (j - 1) (by omega) (by omega) (Or.inl hm))
                hja (ja (j + 1) (by omega) hlt (Or.inl hrM)) (by omega) (by omega)
            simpa [middle, L, h₀, desc, asc] using (sdj.append (List.nil_sublist left)).append
              (sa'.map depth3cBond)
          · have sd := (depth3c_sublist_pair ds (jd (j - 1) (by omega) (by omega) hm)
              hjd (by omega)).reverse.map depth3cBond
            simpa [middle, L, h₀, desc, asc] using (sd.append (List.nil_sublist left)).append sa
      apply depth3c_four_layers hfit _ hleft (depth3c_overlap_symm hleft) hright
      by_cases hnM : N ∈ M
      · simpa [depth3cSupportModel, hnM, middle, desc, asc, D, A, bonds, left, right] using
          four.trans (List.sublist_append_left middle right)
      · simpa [depth3cSupportModel, hnM, middle, desc, asc, D, A, bonds, left, right] using
          four.trans (List.sublist_append_right right middle)
    · have sd := (depth3c_sublist_pair ds hjd
          (jd (j + 1) (by omega) hlt hrM) (by omega)).reverse.map depth3cBond
      have four : [depth3cBond (j + 1), depth3cBond j, L, depth3cBond j] <+ middle := by
        by_cases h₀ : j = 1
        · simpa [middle, L, h₀, left, desc, asc] using (sd.append (List.Sublist.refl left)).append saj
        · by_cases hm : j - 1 ∈ M
          · have sa := (depth3c_sublist_pair asorted (ja (j - 1) (by omega) (by omega) (Or.inl hm))
              hja (by omega)).map depth3cBond
            simpa [middle, L, h₀, desc, asc] using (sd.append (List.nil_sublist left)).append sa
          · have sd' : [j - 1, j, j + 1] <+ D :=
              depth3c_sublist_triple ds (jd (j - 1) (by omega) (by omega) hm) hjd
                (jd (j + 1) (by omega) hlt hrM) (by omega) (by omega)
            simpa [middle, L, h₀, desc, asc] using ((sd'.reverse.map depth3cBond).append
              (List.nil_sublist left)).append saj
      apply depth3c_four_layers hfit _ (depth3c_overlap_symm hright) hleft (depth3c_overlap_symm hleft)
      by_cases hnM : N ∈ M
      · simpa [depth3cSupportModel, hnM, middle, desc, asc, D, A, bonds, left, right] using
          four.trans (List.sublist_append_left middle right)
      · simpa [depth3cSupportModel, hnM, middle, desc, asc, D, A, bonds, left, right] using
          four.trans (List.sublist_append_right right middle)


private def depth3_descentLayer (j : ℕ) : ℕ := if j % 3 = 0 then 0 else 1

private def depth3_ascentLayer (j : ℕ) : ℕ := if j % 3 = 1 then 2 else 3

private def depth3_ordered (a b : Finset ℕ × ℕ) : Prop :=
  (a.1 ∩ b.1).Nonempty → a.2 < b.2

private theorem depth3c_upper (N : ℕ) (hN : 3 ≤ N) (hmodN : N % 3 = 1)
    (P R : Finset ℕ) (hterm : N ∈ P)
    (hP : ∀ j, 1 ≤ j → j < N → j % 3 = 1 → j ∈ P)
    (hA : ∀ j, j ∈ P ∨ j ∈ R → j % 3 ≠ 0) :
    depth3cRunsNat (depth3cSupportModel N P R) 4 := by
  let bonds := List.range' 1 (N - 1)
  let desc := (bonds.filter fun j => j ∉ P).reverse
  let asc := bonds.filter fun j => j ∈ P ∨ j ∈ R
  let D := desc.map fun j => (depth3cBond j, depth3_descentLayer j)
  let A := asc.map fun j => (depth3cBond j, depth3_ascentLayer j)
  let L : Finset ℕ × ℕ := ({1}, 1)
  let U : Finset ℕ × ℕ := ({N}, 3)
  let gates := (D ++ L :: A) ++ [U]
  have hgates : depth3cSupportModel N P R = gates.map Prod.fst := by
    simp [depth3cSupportModel, hterm, gates, U, D, L, A, desc, asc, bonds, List.map_map, List.append_assoc, Function.comp_def]
  have hDesc (j : ℕ) (hj : j ∈ desc) : 1 ≤ j ∧ j < N ∧ j % 3 ≠ 1 := by
    have hh := List.mem_filter.mp (List.mem_reverse.mp hj)
    have hj' := List.mem_range'_1.mp hh.1
    have hjM : j ∉ P := of_decide_eq_true hh.2
    have hl : 1 ≤ j := hj'.1
    have hu : j < N := by omega
    exact ⟨hl, hu, fun h => hjM (hP j hl hu h)⟩
  have hAsc (j : ℕ) (hj : j ∈ asc) : 1 ≤ j ∧ j < N ∧ j % 3 ≠ 0 := by
    have hh := List.mem_filter.mp hj
    have hj' := List.mem_range'_1.mp hh.1
    have hjMR : j ∈ P ∨ j ∈ R := of_decide_eq_true hh.2
    exact ⟨hj'.1, by omega, hA j hjMR⟩
  have hDpair : D.Pairwise depth3_ordered := by
    rw [List.pairwise_map]
    have hOrd : desc.Pairwise (· > ·) :=
      (List.Pairwise.filter (fun j => decide (j ∉ P)) (List.pairwise_lt_range' 1)).reverse
    apply hOrd.imp_of_mem
    intro a b ha hb hab hov
    have h₁ := hDesc a ha
    have h₂ := hDesc b hb
    have hi := depth3c_bond_overlap a b hov
    have hd : a = b + 1 := by omega
    have ha' : a % 3 = 0 := by omega
    have hb' : b % 3 ≠ 0 := by omega
    simp [depth3_descentLayer, ha', hb']
  have hApair : A.Pairwise depth3_ordered := by
    rw [List.pairwise_map]
    have hOrd : asc.Pairwise (· < ·) :=
      List.Pairwise.filter (fun j => decide (j ∈ P ∨ j ∈ R)) (List.pairwise_lt_range' 1)
    apply hOrd.imp_of_mem
    intro a b ha hb hab hov
    have h₁ := hAsc a ha
    have h₂ := hAsc b hb
    have hi := depth3c_bond_overlap a b hov
    have hd : b = a + 1 := by omega
    have ha' : a % 3 = 1 := by omega
    have hb' : b % 3 ≠ 1 := by omega
    simp [depth3_ascentLayer, ha', hb']
  have hDsmall (j : ℕ) : depth3_descentLayer j < 2 := by
    unfold depth3_descentLayer
    split <;> decide
  have hAsmall (j : ℕ) : depth3_ascentLayer j < 4 := by
    unfold depth3_ascentLayer
    split <;> decide
  have hpair : gates.Pairwise depth3_ordered := by
    apply List.pairwise_append.mpr
    refine ⟨?_, by simp, ?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨hDpair, List.pairwise_cons.mpr ⟨?_, hApair⟩, ?_⟩
      · intro g hg
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
        intro _
        change 1 < depth3_ascentLayer j
        unfold depth3_ascentLayer
        split <;> decide
      · intro g hg b hb
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
        rcases List.mem_cons.mp hb with rfl | ha
        · intro hov
          have hi := depth3c_point_overlap (depth3c_overlap_symm hov)
          have hs := hDesc j hj
          omega
        · obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
          intro _
          change depth3_descentLayer j < depth3_ascentLayer k
          unfold depth3_ascentLayer
          have hh := hDsmall j
          split <;> omega
    · intro g hg b hb
      obtain rfl := List.mem_singleton.mp hb
      rcases List.mem_append.mp hg with hd | hl
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
        intro _
        change depth3_descentLayer j < 3
        have hh := hDsmall j
        omega
      · rcases List.mem_cons.mp hl with rfl | ha
        · intro _
          change 1 < 3
          decide
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
          intro hov
          have hi := depth3c_point_overlap (depth3c_overlap_symm hov)
          have hs := hAsc j hj
          omega
  have hsmall : ∀ g ∈ gates, g.2 < 4 := by
    intro g hg
    rcases List.mem_append.mp hg with hm | hu
    · rcases List.mem_append.mp hm with hd | ha
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
        have hh := hDsmall j
        change depth3_descentLayer j < 4
        omega
      · rcases List.mem_cons.mp ha with rfl | ha'
        · change 1 < 4
          decide
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha'
          exact hAsmall j
    · obtain rfl := List.mem_singleton.mp hu
      change 3 < 4
      decide
  rw [hgates]
  refine ⟨fun i => (gates.getD i (∅,0)).2, ?_, ?_⟩
  · intro i hi
    have hi' : i < gates.length := by simpa using hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using
      hsmall gates[i] (List.getElem_mem hi')
  · intro j hj i hi hov
    have hj' : j < gates.length := by simpa using hj
    have hi' : i < gates.length := hi.trans hj'
    have hh := hpair.rel_getElem_of_lt hi' hj' hi
    simp only [depth3_ordered] at hh
    apply hh |> fun hp => by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        List.getElem?_eq_getElem hj'] using hp (by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
            List.getElem?_eq_getElem hj'] using hov)


theorem wishpool_solution : wishpool_target_prop := by
  intro m r hm hr hmr
  let N := 3 * m - 2
  let p := depth3cPlacement r
  let P := (Finset.Icc 1 N).filter (fun i => p i = .plus)
  let R := (Finset.Icc 1 N).filter (fun i => p i = .rho)
  have hN : 3 ≤ N := by dsimp [N]; omega
  have hmodN : N % 3 = 1 := by dsimp [N]; omega
  have hplus (i : ℕ) (hi : i % 3 = 1) : p i = .plus := by
    simp [p, depth3cPlacement, hi]
  have hminus (i : ℕ) (hi : 1 ≤ i) : p i = .minus ↔ i % 3 = 0 := by
    have hpos : 0 < i := hi
    simp [p, depth3cPlacement, hpos]
    split <;> simp_all
  have hrho (i : ℕ) (hi : 1 ≤ i) : p i = .rho ↔ i % 3 = 2 ∧ i < 3 * r := by
    have hpos : 0 < i := hi
    simp [p, depth3cPlacement, hpos]
    split <;> simp_all
  have hMset : (Finset.Icc 1 N).filter (fun i => p i = .minus) =
      (Finset.range (m - 1)).image (fun k => 3 * (k + 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hi, hb⟩, hh⟩
      have hz := (hminus i hi).mp hh
      exact ⟨i / 3 - 1, by dsimp [N] at hb; omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      have hi : 1 ≤ 3 * (k + 1) := by omega
      exact ⟨⟨hi, by dsimp [N]; omega⟩, (hminus _ hi).mpr (by omega)⟩
  have hRset : R = (Finset.range r).image (fun k => 3 * k + 2) := by
    ext i
    simp only [R, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hi, _⟩, hh⟩
      have hz := (hrho i hi).mp hh
      exact ⟨i / 3, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      have hi : 1 ≤ 3 * k + 2 := by omega
      exact ⟨⟨hi, by dsimp [N]; omega⟩, (hrho _ hi).mpr ⟨by omega, by omega⟩⟩
  have hcard (k a b : ℕ) (h : ∀ i j, a * i + b = a * j + b → i = j) :
      ((Finset.range k).image (fun j => a * j + b)).card = k := by
    rw [Finset.card_image_of_injective _ (fun i j e => h i j e), Finset.card_range]
  have hcardM : ((Finset.range (m - 1)).image (fun k => 3 * (k + 1))).card = m - 1 := by
    rw [Finset.card_image_of_injective _ (by intro i j e; dsimp at e; omega), Finset.card_range]
  have hcardR : R.card = r := by
    rw [hRset]
    exact hcard _ 3 2 (by intro i j e; omega)
  have hterm : p N ≠ .rho := by rw [hplus N hmodN]; decide
  refine ⟨⟨hterm, hMset ▸ hcardM, hcardR⟩, ?_, ?_⟩
  · apply (depth3c_runsNat_iff _ _).mp
    rw [depth3c_support_eq N p (by omega) hterm]
    apply depth3c_upper N hN hmodN P R
    · simp [P, hplus N hmodN, show 1 ≤ N by omega]
    · intro j hj hjN hjmod
      simp [P, hj, hjN.le, hplus j hjmod]
    · intro j hj hz
      rcases hj with hj | hj
      · have h := Finset.mem_filter.mp hj
        have hjpos := (Finset.mem_Icc.mp h.1).1
        have hjminus := (hminus j hjpos).mpr hz
        rw [hjminus] at h
        exact Depth3cInhomogeneity.noConfusion h.2
      · have h := Finset.mem_filter.mp hj
        have hjpos := (Finset.mem_Icc.mp h.1).1
        have hjrho := (hrho j hjpos).mp h.2
        omega
  · intro q d hq hfit
    obtain ⟨hqterm, _, hqcount⟩ := hq
    apply (depth3c_runsNat_iff _ _).mpr at hfit
    rw [depth3c_support_eq N q (by omega) hqterm] at hfit
    apply depth3c_lower N hN _ _ _ _ _ hfit
    · intro j hj
      have h := Finset.mem_filter.mp hj
      have hjbounds := Finset.mem_Icc.mp h.1
      have hn : j ≠ N := by
        intro eq
        apply hqterm
        change q N = .rho
        rw [← eq]
        exact h.2
      exact Finset.mem_Icc.mpr ⟨hjbounds.1, by omega⟩
    · rw [Finset.disjoint_left]
      intro j hP hR
      have hp := (Finset.mem_filter.mp hP).2
      have hrr := (Finset.mem_filter.mp hR).2
      rw [hp] at hrr
      exact Depth3cInhomogeneity.noConfusion hrr
    · apply Finset.card_pos.mp
      rw [show ((Finset.Icc 1 N).filter (fun i => q i = .rho)).card = r from hqcount]
      exact hr
