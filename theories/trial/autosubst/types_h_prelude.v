From GV.trial.autosubst Require Import core unscoped.
From Stdlib Require Import Setoid Morphisms Relation_Definitions.
From GV Require types.Points.
Definition fuel : Type := option nat.
Definition tix : Type := (fuel * fuel)%type.
Definition point : Type := GV.types.Points.point.
Definition ubound : Type := GV.types.Points.ubound.
Definition lbound : Type := GV.types.Points.lbound.
Definition bcs : Type := GV.types.Points.bcs.

