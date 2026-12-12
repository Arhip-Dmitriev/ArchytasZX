Remote job queue. Each push to this branch runs job.env on a GitHub runner (16 GB, 4 cores).

job.env keys:
- TAG: job name; the artifact is remote-TAG
- REF: commit or branch of the main code
- LEAN: 1 builds the ArchytasZX Lean library first
- TIMEOUT: minutes before the command is killed
- CMD: shell command run from the code checkout; files written to ./out are uploaded
