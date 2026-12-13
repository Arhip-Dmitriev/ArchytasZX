Remote job queue. Each push to this branch runs job.env on a GitHub runner (16 GB, 4 cores).

job.env keys:
- TAG: job name; the artifact is remote-TAG
- REF: commit or branch of the main code
- LEAN: 1 builds the ArchytasZX Lean library first
- TIMEOUT: minutes before the command is killed
- CMD: shell command run from the code checkout; files written to ./out are uploaded
- CMD_B64: base64 of CMD; takes precedence and allows multi-line commands (remote.sh writes this)

The job fails when the command exits non-zero. fs/ holds the false-set files; point.py EQ! N D OUT builds the false instance from fs/$FS (default fs-b706b5b.json).

Imports come from the job's code checkout (PYTHONPATH=workspace/code plus the editable install). To run another tree in the same job, set PYTHONPATH to that tree explicitly; point.py prints the archytaszx and benchmarks paths it imported.
